//! The optional execution check uses Node's built-in WebAssembly engine.
mod support;

use sator::kernel;
use std::fs;
use support::{Scratch, SATOR};

fn compile(source: &str) -> Vec<u8> {
    kernel::parse(&[("main.sator", source)])
        .unwrap()
        .wasm("main")
        .unwrap()
}

#[test]
fn earlier_boolean_and_binary64_images_are_byte_exact() {
    for (source, image) in [
        (
            "kernel def main(x:U32):U32\n return x << 1\nend",
            concat!(
                "0061736d0100000001060160017f017f03020100070801046d61696e00000a11010f",
                "04017c017c017f017f20004101740b"
            ),
        ),
        (
            "kernel def main(g:Bool, x:U32):U32\n  return select(g, x + 1, 0)\nend\n",
            concat!(
                "0061736d0100000001070160027f7f017f03020100070801046d61696e00000a220120",
                "04017c017c017f017f200041014b0440000b2000047f200141016a0541000b0b"
            ),
        ),
        (
            "kernel def main(a:F64, b:F64):F64\n  m = min(a, b)\n  return m + b\nend\n",
            concat!(
                "0061736d0100000001070160027c7c017c03020100070801046d61696e00000a40013e",
                "05017c017c017f017f017c20002001210321022002200320022003652003200362721b",
                "210620062001a02102200244000000000000f87f20022002611b0b"
            ),
        ),
    ] {
        let expected: Vec<_> = (0..image.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&image[i..i + 2], 16).unwrap())
            .collect();
        assert_eq!(compile(source), expected);
    }
}

#[test]
fn pure_domain_excludes_unsupported_helpers_and_statements() {
    for source in [
        "kernel def main(x:I32):I32\n return I32(F64(x))\nend",
        "kernel def main(i:Fin(4)):I32\n return I32(i)\nend",
        "kernel def main(x:Array(I64)):I64\n return x[0]\nend",
        "kernel def main(x:I32):I32\n y = x\n y = y + 1\n return y\nend",
        "kernel def main(x:I32):I32\n if x < 0\n return -x\n end\n return x\nend",
        "kernel def term(i:U32):I64\n return I64(i)\nend\n\
         kernel def main():I64\n return par_sum(257, term)\nend",
        "def helper(x:Nat):Nat\n x + 1\nend\ndef main(x:I64):I64\n x\nend",
        "def helper(x:I32):I32\n n = Nat(x)\n I32(n)\nend\ndef main(x:I32):I32\n helper(x)\nend",
        "def main(x:I32):I32\n I32(123456789012345678901234567890_nat) + x\nend",
        "def main(x:I32):I32\n select(true, x, I32(Nat(x)))\nend",
        "def omitted():U32\n U32(1.25f64)\nend\ndef main(x:I32):I32\n x\nend",
        "def main(x:I32):I32\n p = pack(x, x)\n p.0\nend",
        // Unsigned-only modules still pass through the existing binary64 checks.
        "kernel def main(x:U64):U64\n return x << 1\nend",
        "kernel def main(x:U64):U64\n return x + 1\nend",
    ] {
        let module = kernel::parse(&[("bad.sator", source)]).unwrap();
        assert!(module.wasm("main").is_err(), "{source}");
    }
}

const NESTED: &str = r#"
def loop(n:U32, x:I64, y:I64):I64
  if n == 0
    x
  else
    m = min(y, x / y)
    max(abs(x), m) + loop(n - 1, x - 3, y)
  end
end
def main(flag:Bool, x:I64, y:I64):I64
  if flag && (y == 0 || x / y == 0)
    select(y == 0, x, x / y)
  else
    loop(3, x, y)
  end
end
"#;

#[test]
fn cli_publishes_only_a_supported_unverified_module() {
    let dir = Scratch::new("signed-wasm");
    let args = [
        "build",
        "main.sator",
        "--target",
        "wasm",
        "-o",
        "module.wasm",
    ];
    dir.file("main.sator", NESTED);
    dir.run(SATOR, &args, true);
    let path = dir.0.join("module.wasm");
    let expected = compile(NESTED);
    assert_eq!(fs::read(&path).unwrap(), expected);
    // Use an absent path so refusing to overwrite a valid file cannot
    // accidentally satisfy a negative test.
    fs::remove_file(&path).unwrap();
    let mut verified = args.to_vec();
    verified.push("--verified");
    dir.run(SATOR, &verified, false);
    assert!(!path.exists());
    for source in [
        "def main(x:I64):I64\n I64(Nat(x))\nend",
        "def main(x:I32):I32\n x >> -1i32\nend",
        "def main():I32\n 2147483648\nend",
        "def main():I64\n -9223372036854775809\nend",
    ] {
        dir.file("main.sator", source);
        dir.run(SATOR, &args, false);
        assert!(!path.exists(), "{source}");
    }
    dir.file(
        "main.sator",
        "kernel def main(x:I32):I32\n return x + 1\nend",
    );
    for mode in [false, true] {
        let mut evidence = vec!["evidence", "main.sator", "-o", "evidence"];
        if mode {
            evidence.push("--binary64");
        }
        dir.run(env!("CARGO_BIN_EXE_tenet"), &evidence, false);
        assert!(!dir.0.join("evidence").exists());
    }
    dir.run(
        SATOR,
        &["run", "main.sator", "--check-f64", "--", "5"],
        false,
    );
}

fn operations(dir: &Scratch, width: usize) {
    let signed = format!("I{width}");
    let unsigned = format!("U{width}");
    for (name, result, expr) in [
        ("sum", "S", "x + y"),
        ("difference", "S", "x - y"),
        ("product", "S", "x * y"),
        ("quotient", "S", "x / y"),
        ("remainder", "S", "x % y"),
        ("negative", "S", "-x"),
        ("absolute", "S", "abs(x)"),
        ("complement", "S", "~x"),
        ("logic", "S", "(x & y) | (x ^ y)"),
        ("minimum", "S", "min(x, y)"),
        ("maximum", "S", "max(x, y)"),
        ("lt", "Bool", "x < y"),
        ("gt", "Bool", "x > y"),
        ("le", "Bool", "x <= y"),
        ("ge", "Bool", "x >= y"),
        ("eq", "Bool", "x == y"),
        ("ne", "Bool", "x != y"),
        ("left32", "S", "x << k"),
        ("left64", "S", "x << n"),
        ("right32", "S", "x >> k"),
        ("right64", "S", "x >> n"),
        ("unsignedLess", "Bool", "U(x) < U(y)"),
        ("unsignedRight", "U", "U(x) >> k"),
        ("unsignedDivision", "U", "U(x) / U(y)"),
        ("unsignedRemainder", "U", "U(x) % U(y)"),
        ("signed32", "I32", "I32(x)"),
        ("signed64", "I64", "I64(x)"),
        ("unsigned32", "U32", "U32(x)"),
        ("unsigned64", "U64", "U64(x)"),
        ("fromUnsigned", "I64", "I64(U(x))"),
        ("fromUnsignedLow", "I32", "I32(U(x))"),
    ] {
        let ty = match result {
            "S" => &signed,
            "U" => &unsigned,
            _ => result,
        };
        let expr = expr.replace("U(", &format!("{unsigned}("));
        let src =
            format!("kernel def main(x:{signed},y:{signed},k:U32,n:U64):{ty}\n return {expr}\nend");
        fs::write(dir.0.join(format!("{name}{width}.wasm")), compile(&src)).unwrap();
    }
}

#[test]
#[ignore = "requires Node with WebAssembly and BigInt"]
fn node_compares_signed_words_with_independent_integer_arithmetic() {
    let dir = Scratch::new("signed-node");
    for width in [32, 64] {
        operations(&dir, width);
    }
    fs::write(dir.0.join("nested.wasm"), compile(NESTED)).unwrap();
    for (name, source) in [
        ("min32", "def main():I32\n -2147483648\nend"),
        ("min64", "def main():I64\n -9223372036854775808_i64\nend"),
        ("max64", "def main():I64\n 9223372036854775807\nend"),
        (
            "high64",
            "def main():I64\n I64(0xffffffffffffffbf_u64)\nend",
        ),
    ] {
        fs::write(dir.0.join(format!("{name}.wasm")), compile(source)).unwrap();
    }
    dir.file("check.cjs", ORACLE);
    dir.run("node", &["check.cjs"], true);
}

const ORACLE: &str = r#"
const {readFileSync} = require('node:fs')
const assert = require('node:assert/strict')
const cache = new Map()
function load(name) {
  if (!cache.has(name)) {
    const mod = new WebAssembly.Module(readFileSync(name + '.wasm'))
    assert.deepEqual(WebAssembly.Module.imports(mod), [])
    assert.deepEqual(WebAssembly.Module.exports(mod), [{name: 'main', kind: 'function'}])
    cache.set(name, new WebAssembly.Instance(mod).exports.main)
  }
  return cache.get(name)
}
const signed = BigInt.asIntN
const unsigned = BigInt.asUintN
for (const width of [32, 64]) {
  const arg = x => width === 32 ? Number(x) : x
  const min = -(1n << BigInt(width - 1))
  const values = [min, min+1n, -1023n, -65n, -64n, -31n, -3n, -1n, 0n, 1n, 2n,
                  7n, 31n, 32n, 33n, 63n, 64n, 65n, 127n, 128n, -min-1n]
  for (const x of values) for (const y of values) {
    const u = unsigned(width, x), v = unsigned(width, y)
    const k = unsigned(32, y), n = unsigned(64, (y << 32n) + x)
    const a = k % BigInt(width), b = n % BigInt(width)
    const args = [arg(x), arg(y), Number(k), n]
    const expected = {
      sum: x+y, difference: x-y, product: x*y, negative: -x, absolute: x<0n ? -x : x,
      complement: ~x, logic: x|y, minimum: x<y ? x : y, maximum: x>y ? x : y,
      lt: x<y, gt: x>y, le: x<=y, ge: x>=y, eq: x===y, ne: x!==y,
      left32: x<<a, left64: x<<b, right32: x>>a, right64: x>>b,
      unsignedLess: u<v, unsignedRight: u>>a
    }
    if (y === 0n) {
      for (const op of ['quotient','remainder','unsignedDivision','unsignedRemainder'])
        assert.throws(() => load(op+width)(...args), WebAssembly.RuntimeError)
    } else {
      Object.assign(expected, {quotient: x/y, remainder: x%y, unsignedDivision: u/v, unsignedRemainder: u%v})
    }
    for (const [op, value] of Object.entries(expected)) {
      const want = typeof value === 'boolean' ? Number(value) : arg(signed(width, value))
      assert.equal(load(op+width)(...args), want, [op,width,x,y].join(' '))
    }
    for (const [op, want] of Object.entries({
      signed32: Number(signed(32,x)), unsigned32: Number(signed(32,x)),
      signed64: x, unsigned64: x, fromUnsigned: signed(64,u), fromUnsignedLow: Number(signed(32,u))
    })) assert.equal(load(op+width)(...args), want, [op,width,x].join(' '))
  }
}
assert.equal(load('min32')(), -2147483648)
assert.equal(load('min64')(), -(1n<<63n))
assert.equal(load('max64')(), (1n<<63n)-1n)
assert.equal(load('high64')(), -65n)
const f = load('nested')
assert.equal(f(1,42n,0n),42n)
assert.equal(f(1,-1n,3n),0n)
assert.throws(() => f(0,42n,0n), WebAssembly.RuntimeError)
assert.throws(() => f(2,42n,3n), WebAssembly.RuntimeError)
assert.throws(() => f(-1,42n,3n), WebAssembly.RuntimeError)
assert.equal(f(0,10n,-1n),10n+7n+4n+1n)
"#;
