// Sequential integer kernel. The ROM can only be created from a checked
// program. Descriptors store argument count, local count and start PC.
localparam IDLE=0, GET=1, RUN=2, FILL=3;
reg [1:0] state;
reg [31:0] stack [0:1023];
reg [31:0] heap [0:4095];
reg [14:0] saved_pc [0:63];
reg [9:0] saved_base [0:63];
reg [6:0] depth;
reg [10:0] sp;
reg [9:0] base;
reg [12:0] free_word;
reg [11:0] left;
reg [31:0] fill;
reg [26:0] cycles;
wire [7:0] op=ins[39:32];
wire [31:0] imm=ins[31:0];
wire [6:0] arity=imm[31:25];
wire [9:0] locals=imm[24:15];
wire [31:0] a=stack[sp-2], b=stack[sp-1];
assign arg_index=sp[5:0];

task fail;
  begin
    done<=1;
    trap<=1;
    state<=IDLE;
  end
endtask

always @(posedge clk) begin
  if (reset) begin
    state<=IDLE;
    done<=0;
    trap<=0;
    result<=0;
    pc<=0;
    sp<=0;
  end else if (state==IDLE) begin
    if (start) begin
      pc<=ENTRY;
      sp<=0;
      depth<=0;
      base<=0;
      cycles<=0;
      free_word<=1;
      done<=0;
      trap<=0;
      result<=0;
      state<=GET;
    end
  end else if (cycles>=100000000 || sp>=1024) begin
    fail;
  end else begin
    cycles<=cycles+1;
    case (state)
      GET: begin
        if (sp==arity) state<=RUN;
        else if (BOOLS[arg_index] && arg>1) fail;
        else begin
          stack[sp]<=arg;
          sp<=sp+1;
        end
      end
      FILL: begin
        heap[free_word]<=fill;
        free_word<=free_word+1;
        left<=left-1;
        if (left==1) state<=RUN;
      end
      RUN: begin
        pc<=pc+1;
        case (op)
          8'hf0: begin
            base<=sp-arity;
            sp<=sp-arity+locals;
            pc<=imm[14:0];
          end
          8'h02, 8'h03, 8'h0b: begin end
          8'h04, 8'h0d: begin
            sp<=sp-1;
            if ((b==0)==(op==4)) pc<=imm[14:0];
          end
          8'h05, 8'h0c: pc<=imm[14:0];
          8'h0f: begin
            if (depth==0) begin
              result<=imm[0] ? b : 0;
              done<=1;
              state<=IDLE;
            end else begin
              if (imm[0]) stack[base]<=b;
              sp<={1'b0,base}+imm[0];
              depth<=depth-1;
              pc<=saved_pc[depth-1];
              base<=saved_base[depth-1];
            end
          end
          8'h10: begin
            if (imm==0) begin
              if (b>=heap[a]) fail;
              else begin
                stack[sp-2]<=a+b+1;
                sp<=sp-1;
              end
            end else if (imm==1) begin
              if (a>=4096-free_word) fail;
              else begin
                heap[free_word]<=a;
                stack[sp-2]<=free_word;
                free_word<=free_word+1;
                sp<=sp-1;
                if (a!=0) begin
                  left<=a[11:0];
                  fill<=b;
                  state<=FILL;
                end
              end
            end else if (depth>=64) fail;
            else begin
              saved_pc[depth]<=pc+1;
              saved_base[depth]<=base;
              depth<=depth+1;
              pc<=imm[14:0]-2;
            end
          end
          8'h1a: sp<=sp-1;
          8'h1b: begin
            if (b==0) stack[sp-3]<=a;
            sp<=sp-2;
          end
          8'h20, 8'h41: begin
            stack[sp]<=op==8'h41 ? imm : stack[base+imm];
            sp<=sp+1;
          end
          8'h21: begin
            stack[base+imm]<=b;
            sp<=sp-1;
          end
          8'h28: stack[sp-1]<=heap[b];
          8'h36: begin
            heap[a]<=b;
            sp<=sp-2;
          end
          8'h45: stack[sp-1]<=b==0;
          default: begin
            sp<=sp-1;
            case (op)
              8'h46: stack[sp-2]<=a==b;
              8'h47: stack[sp-2]<=a!=b;
              8'h49: stack[sp-2]<=a<b;
              8'h4b: stack[sp-2]<=a>b;
              8'h4d: stack[sp-2]<=a<=b;
              8'h4f: stack[sp-2]<=a>=b;
              8'h6a: stack[sp-2]<=a+b;
              8'h6b: stack[sp-2]<=a-b;
              8'h6c: stack[sp-2]<=a*b;
              8'h6e: if (b==0) fail; else stack[sp-2]<=a/b;
              8'h70: if (b==0) fail; else stack[sp-2]<=a%b;
              8'h71: stack[sp-2]<=a&b;
              8'h72: stack[sp-2]<=a|b;
              8'h73: stack[sp-2]<=a^b;
              8'h74: stack[sp-2]<=a<<b[4:0];
              8'h76: stack[sp-2]<=a>>b[4:0];
              default: fail;
            endcase
          end
        endcase
      end
      default: fail;
    endcase
  end
end
endmodule
