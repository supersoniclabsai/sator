"""Compare sequential synthesizable arithmetic against the Soft64 test oracle."""
from pathlib import Path
import subprocess
import tempfile

from check_soft64 import ROOT, bits, cases, oracle

BENCH = """
module test;
  reg clk=0, reset=1, start=0;
  reg [7:0] op;
  reg [63:0] x,y,want;
  wire [63:0] result;
  wire done;
  integer f,n=0,t;
  sator_fpu64 unit(clk,reset,start,op,x,y,done,result);
  always #1 clk=~clk;
  initial begin
    f = $fopen("vectors","r");
    @(negedge clk); reset=0;
    while ($fscanf(f,"%h %h %h %h",op,x,y,want)==4) begin
      start=1; @(negedge clk); start=0;
      t=0;
      while (done!==1'b1 && t < 256) begin @(negedge clk); t=t+1; end
      if (done!==1'b1 || result!==want)
        $fatal(1,"op=%h x=%h y=%h expected=%h got=%h cycles=%d",op,x,y,want,result,t);
      n=n+1;
    end
    $display("synthetic F64 RTL: %0d bitwise comparisons passed", n);
    $finish;
  end
endmodule
"""


def vectors():
    yield from cases()
    # A significand carry can lift a product across the half-subnormal threshold.
    for shift in range(1, 1023, 11):
        for a in (1., 1.5, 1.9999999999999998):
            yield bits(a * 2.**-shift), bits(1.5 * 2.**(shift-1076)), "0"


def main():
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        (tmp / "tb.v").write_text(BENCH)
        count = 0
        with (tmp / "vectors").open("w") as f:
            for x, y, s in vectors():
                expected = oracle(x, y, s)
                for op, i in [(0xa0,0), (0xa1,1), (0xa2,2), (0xa3,3), (0x9f,5), (0xb8,10), (0xfc,12)]:
                    f.write(f"{op:x} {x:x} {y:x} {expected[i]:x}\n")
                    count += 1
        subprocess.run(["iverilog", "-g2012", "-Wall", "-o", "test", ROOT / "opera/fpu64.v", "tb.v"],
                       cwd=tmp, check=True)
        out = subprocess.check_output(["vvp", "test"], cwd=tmp, text=True, timeout=180)
        if out.splitlines()[0] != f"synthetic F64 RTL: {count} bitwise comparisons passed":
            raise SystemExit(out)
        print(out.strip())


if __name__ == "__main__":
    main()
