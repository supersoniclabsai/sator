// Clocked executor for the ROM emitted by rtl64.sator. Each active call
// owns its arguments, zeroed locals and operand stack in one 1024-word RAM.
// Return addresses and caller bases are separate. A trap also pulses done.
module sator_rtl64 #(
  parameter ENTRY=0, COUNT=0, parameter [63:0] WORDS=0
)(
  input wire clk,reset,start,
  input wire [63:0] arg,
  output wire [5:0] arg_index,
  output reg done,trap,
  output reg [63:0] result,
  output reg [15:0] pc,
  input wire [71:0] ins
);
  localparam IDLE=0, LOAD=1, CLEAR=2, FETCH=3, TOP=4, SECOND=5,
             THIRD=6, STORE=7, FLOAT=8, MULDIV=9;
  reg [3:0] state, resume;
  reg [10:0] sp;
  reg [9:0] base;
  reg [5:0] level;
  // Prefetch the return address during FETCH. A synchronous port lets
  // synthesis use block RAM instead of a wide bank of flip-flops.
  (* ram_style = "block" *) reg [25:0] frames [0:63];
  reg [25:0] saved;
  always @(posedge clk) saved <= frames[level-6'd1];
  reg [7:0] remaining;
  reg [20:0] fuel;
  wire [7:0] op = ins[71:64];
  wire [63:0] imm = ins[63:0];
  assign arg_index = sp[5:0];

  reg [63:0] ram [0:1023];
  reg [63:0] x, y, cond, value;
  reg [9:0] dst;
  wire [9:0] rd = (state == FETCH && op == 8'h20) ? base + imm[9:0] :
                  state == TOP ? sp - 2 : state == SECOND ? sp - 3 : sp - 1;
  always @(posedge clk) begin
    if (state == STORE) ram[dst] <= value;
    x <= ram[rd];
  end

  task store;
    input [9:0] address;
    input [63:0] v;
    input [3:0] next;
    begin dst <= address; value <= v; resume <= next; state <= STORE; end
  endtask
  task fail;
    begin state <= IDLE; trap <= 1; done <= 1; result <= 0; end
  endtask
  task replace_top;
    input [63:0] v;
    begin store(sp-1,v,FETCH); pc <= pc+1; end
  endtask
  task combine;
    input [63:0] v;
    begin store(sp-2,v,FETCH); sp <= sp-1; pc <= pc+1; end
  endtask

  wire unary_fp = op == 8'h9f || op == 8'hb8 || op == 8'hfc;
  wire binary_fp = op >= 8'ha0 && op <= 8'ha3;
  wire launch = (state == TOP && unary_fp) || (state == SECOND && binary_fp);
  wire fp_done;
  wire [63:0] fp_result;
  sator_fpu64 fp(clk,reset,launch,op,x,y,fp_done,fp_result);

  wire unordered = (x[62:0] > 63'h7ff0000000000000 || y[62:0] > 63'h7ff0000000000000);
  wire equal = !unordered && (x == y || !(|x[62:0] || |y[62:0]));
  wire less = !unordered && !equal && (x[63] != y[63] ? x[63] :
              x[63] ? x[62:0] > y[62:0] : x[62:0] < y[62:0]);
  reg [31:0] lhs, rhs, acc;
  reg [5:0] count;
  wire [32:0] dividend = {acc,lhs[31]};
  wire [31:0] quotient = {lhs[30:0],dividend >= rhs};
  wire [31:0] residue = dividend >= rhs ? dividend - rhs : dividend;
  wire [31:0] product = acc + (rhs[0] ? lhs : 0);

  always @(posedge clk) begin
    done <= 0; trap <= 0;
    if (reset) begin
      state <= IDLE; sp <= 0; pc <= 0; result <= 0;
    end else case (state)
      IDLE: if (start) begin
        pc <= ENTRY; sp <= 0; level <= 0; base <= 0;
        fuel <= 2000000;
        state <= COUNT == 0 ? FETCH : LOAD;
      end
      LOAD: begin
        if (WORDS[arg_index] && |arg[63:32]) fail();
        else begin
          store(sp,arg,sp+1 == COUNT ? FETCH : LOAD);
          sp <= sp+1;
        end
      end
      STORE: state <= resume;
      CLEAR: begin
        store(sp,0,remaining == 1 ? FETCH : CLEAR);
        sp <= sp+1; remaining <= remaining-1;
      end
      FETCH: begin
        fuel <= fuel-1;
        if (!fuel) fail();
        else case (op)
          8'hf0: begin
            if (sp < imm[31:24] || sp + imm[23:16] > 1024 || !imm[23:16]) fail();
            else begin
              base <= sp - imm[31:24]; remaining <= imm[23:16];
              pc <= imm[15:0]; state <= CLEAR;
            end
          end
          8'h10: begin
            if (level == 63) fail();
            else begin
              frames[level] <= {base,pc+16'd1};
              level <= level+1; pc <= imm[15:0];
            end
          end
          8'h05: pc <= imm[15:0];
          8'h41: begin
            if (sp >= 1024) fail();
            else begin store(sp,imm,FETCH); sp <= sp+1; pc <= pc+1; end
          end
          8'h00: fail();
          default: state <= TOP;
        endcase
      end
      TOP: case (op)
        8'h20: begin
          if (sp >= 1024) fail();
          else begin store(sp,x,FETCH); sp <= sp+1; pc <= pc+1; end
        end
        8'h21: begin store(base+imm[9:0],x,FETCH); sp <= sp-1; pc <= pc+1; end
        8'h04: begin sp <= sp-1; pc <= x == 0 ? imm[15:0] : pc+1; state <= FETCH; end
        8'h0b: begin
          if (level == 0) begin result <= x; done <= 1; state <= IDLE; end
          else begin
            store(base,x,FETCH); sp <= {1'b0,base}+1;
            {base,pc} <= saved; level <= level-1;
          end
        end
        8'h45: replace_top(x == 0);
        8'h99: replace_top({1'b0,x[62:0]});
        8'h9a: replace_top({~x[63],x[62:0]});
        8'ha7: replace_top({32'b0,x[31:0]});
        8'had,8'hbd,8'hbf: begin pc <= pc+1; state <= FETCH; end
        8'h9f,8'hb8,8'hfc: state <= FLOAT;
        default: begin y <= x; state <= SECOND; end
      endcase
      SECOND: case (op)
        8'h1b: begin cond <= y; y <= x; state <= THIRD; end
        8'h46: combine(x == y);
        8'h47: combine(x != y);
        8'h49: combine(x < y);
        8'h4b: combine(x > y);
        8'h4d: combine(x <= y);
        8'h4f: combine(x >= y);
        8'h61: combine(equal);
        8'h62: combine(!equal);
        8'h63: combine(less);
        8'h64: combine(!unordered && !equal && !less);
        8'h65: combine(less || equal);
        8'h66: combine(!unordered && !less);
        8'h6a: combine({32'b0,x[31:0]+y[31:0]});
        8'h6b: combine({32'b0,x[31:0]-y[31:0]});
        8'h6c,8'h6e,8'h70: begin
          if (op != 8'h6c && y == 0) fail();
          else begin
            lhs <= x[31:0]; rhs <= y[31:0]; acc <= 0;
            count <= 32; state <= MULDIV;
          end
        end
        8'h71: combine(x & y);
        8'h72,8'h84: combine(x | y);
        8'h73: combine(x ^ y);
        8'h74: combine({32'b0,x[31:0] << y[4:0]});
        8'h76: combine({32'b0,x[31:0] >> y[4:0]});
        8'h86,8'h88: begin
          if (y != 32) fail();
          else combine(op == 8'h86 ? x << 32 : x >> 32);
        end
        8'ha0,8'ha1,8'ha2,8'ha3: state <= FLOAT;
        default: fail();
      endcase
      THIRD: begin
        store(sp-3,cond == 0 ? y : x,FETCH); sp <= sp-2; pc <= pc+1;
      end
      FLOAT: if (fp_done) begin
        if (unary_fp) replace_top(fp_result);
        else combine(fp_result);
      end
      MULDIV: begin
        count <= count-1;
        if (op == 8'h6c) begin
          acc <= product; lhs <= lhs << 1; rhs <= rhs >> 1;
          if (count == 1) combine(product);
        end else begin
          acc <= residue; lhs <= quotient;
          if (count == 1) combine(op == 8'h6e ? quotient : residue);
        end
      end
      default: fail();
    endcase
  end
endmodule
