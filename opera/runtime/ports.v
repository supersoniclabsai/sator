(input wire clk, reset, start,
 input wire [31:0] arg, output wire [5:0] arg_index,
 output reg done, trap, output reg [31:0] result);
reg [14:0] pc;
reg [39:0] ins;
