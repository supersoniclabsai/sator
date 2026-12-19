// Shared binary64 datapath for OPERA's sequential FPGA target.
// Request only when idle. Done pulses for one cycle. No real-valued
// primitives, vendor IP or host conversions. Exponents are unbiased.
module sator_fpu64(
  input wire clk, reset, start,
  input wire [7:0] op,
  input wire [63:0] x, y,
  output reg done, output reg [63:0] result
);
  localparam [63:0] NAN = 64'h7ff8000000000000;
  localparam [62:0] INF = 63'h7ff0000000000000;
  localparam IDLE=0, ALIGN=1, ADD=2, NORM=3, PACK=4, PREP=5,
             MULT=6, DIVIDE=7, ROOT=8, PRODUCT=9, QUOTIENT=10;
  reg [3:0] state;
  reg [7:0] mode;
  reg negative, subtract;
  reg signed [13:0] e, eb;
  // Bit 55 is the implicit one. Bits 2..0 are guard, round and sticky.
  reg [56:0] a, b;
  reg [5:0] count;
  reg [111:0] work;
  reg [57:0] rem;
  reg [55:0] q;

  function [56:0] sig;
    input [63:0] v;
    sig = {1'b0, |v[62:52], v[51:0], 3'b0};
  endfunction
  function signed [13:0] exponent;
    input [63:0] v;
    exponent = v[62:52] == 0 ? -14'sd1022 : $signed({3'b0,v[62:52]}) - 14'sd1023;
  endfunction
  function [56:0] jam;
    input [56:0] v;
    jam = {1'b0, v[56:2], |v[1:0]};
  endfunction
  task finish;
    input [63:0] v;
    begin result <= v; done <= 1; state <= IDLE; end
  endtask

  wire [63:0] rhs = {y[63] ^ (op == 8'ha1), y[62:0]};
  wire swap = x[62:0] < y[62:0];
  wire [63:0] big = swap ? rhs : x;
  wire [63:0] small_arg = swap ? x : rhs;
  wire prod_sign = x[63] ^ y[63];
  wire zx = x[62:0] == 0, zy = y[62:0] == 0;
  wire ix = x[62:0] == INF, iy = y[62:0] == INF;
  wire nx = x[62:0] > INF, ny = y[62:0] > INF;
  wire [53:0] rounded = {1'b0,a[55:3]} + (a[2] && (a[3] || |a[1:0]));
  wire [13:0] biased = e + 14'sd1023 + $signed({13'b0,rounded[53]});
  wire [57:0] trial = {q,2'b01};
  wire [57:0] brought = {rem[55:0],work[111:110]};

  always @(posedge clk) begin
    done <= 0;
    if (reset) state <= IDLE;
    else case (state)
      IDLE: if (start) begin
        mode <= op;
        case (op)
          8'ha0, 8'ha1: begin
            if (nx || ny || (ix && iy && x[63] != rhs[63])) finish(NAN);
            else if (ix || iy || small_arg[62:0] == 0)
              finish(zx && zy ? {x[63] & rhs[63],63'b0} : big);
            else begin
              negative <= big[63];
              subtract <= big[63] != small_arg[63];
              a <= sig(big); b <= sig(small_arg);
              e <= exponent(big); eb <= exponent(small_arg);
              state <= ALIGN;
            end
          end
          8'ha2, 8'ha3, 8'h9f: begin
            if (op == 8'h9f && zx) finish(x);
            else if (op == 8'h9f && (nx || x[63])) finish(NAN);
            else if (op == 8'h9f && ix) finish(x);
            else if (op != 8'h9f && (nx || ny)) finish(NAN);
            else if (op == 8'ha2 && ((ix && zy) || (iy && zx))) finish(NAN);
            else if (op == 8'ha3 && ((ix && iy) || (zx && zy))) finish(NAN);
            else if (op == 8'ha2 && (ix || iy)) finish({prod_sign,INF});
            else if (op == 8'ha3 && (ix || zy)) finish({prod_sign,INF});
            else if (zx || (op == 8'ha2 && zy) || (op == 8'ha3 && iy))
              finish({prod_sign,63'b0});
            else begin
              a <= sig(x); b <= sig(y);
              e <= exponent(x); eb <= exponent(y);
              negative <= op == 8'h9f ? 0 : prod_sign;
              state <= PREP;
            end
          end
          8'hb8: begin
            negative <= 0; e <= 14'sd52;
            a <= {22'b0,x[31:0],3'b0};
            state <= NORM;
          end
          8'hfc: begin
            if (x[63] || nx || x[62:52] < 1023) finish(0);
            else if (x[62:52] >= 1055) finish(64'hffffffff);
            else finish({11'b0,1'b1,x[51:0]} >> (1075 - x[62:52]));
          end
          default: finish(NAN);
        endcase
      end
      ALIGN: begin
        if (e == eb) state <= ADD;
        else if (e - eb > 14'sd56) begin b <= 1; state <= ADD; end
        else begin b <= jam(b); eb <= eb + 1; end
      end
      ADD: begin a <= subtract ? a - b : a + b; state <= NORM; end
      PREP: begin
        if (!a[55]) begin a <= a << 1; e <= e - 1; end
        else if (mode != 8'h9f && !b[55]) begin b <= b << 1; eb <= eb - 1; end
        else begin
          q <= 0; rem <= 0;
          if (mode == 8'ha2) begin
            e <= e + eb;
            work <= {59'b0,b[55:3]}; count <= 53; state <= MULT;
          end else if (mode == 8'ha3) begin
            e <= e - eb - (a < b ? 14'sd1 : 14'sd0);
            rem <= a < b ? {a,1'b0} : {1'b0,a};
            count <= 56; state <= DIVIDE;
          end else begin
            // Radicand = significand * 2^(58 + exponent parity).
            work <= e[0] ? {a[55:3],59'b0} : {1'b0,a[55:3],58'b0};
            e <= e >>> 1;
            count <= 56; state <= ROOT;
          end
        end
      end
      MULT: begin
        work <= ({6'b0,work[105:53]} + (work[0] ? a[55:3] : 53'b0)) << 52 |
                {60'b0,work[52:1]};
        count <= count - 1;
        if (count == 1) state <= PRODUCT;
      end
      PRODUCT: begin
        a <= {work[105:50], |work[49:0]};
        state <= NORM;
      end
      DIVIDE: begin
        q <= {q[54:0],rem >= b};
        rem <= (rem >= b ? rem - b : rem) << 1;
        count <= count - 1;
        if (count == 1) state <= QUOTIENT;
      end
      ROOT: begin
        work <= work << 2;
        q <= {q[54:0],brought >= trial};
        rem <= brought >= trial ? brought - trial : brought;
        count <= count - 1;
        if (count == 1) state <= QUOTIENT;
      end
      QUOTIENT: begin a <= {1'b0,q[55:1],q[0] | (|rem)}; state <= NORM; end
      NORM: begin
        if (!a) finish(0);
        else if (a[56]) begin a <= jam(a); e <= e + 1; end
        else if (e < -14'sd1075) finish({negative,63'b0});
        else if (e < -14'sd1022) begin a <= jam(a); e <= e + 1; end
        else if (!a[55] && e > -14'sd1022) begin a <= a << 1; e <= e - 1; end
        else state <= PACK;
      end
      PACK: begin
        if (biased >= 2047) finish({negative,INF});
        else finish({negative, (|rounded[53:52]) ? biased[10:0] : 11'b0, rounded[51:0]});
      end
      default: state <= IDLE;
    endcase
  end
endmodule
