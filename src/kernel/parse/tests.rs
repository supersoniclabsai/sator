use super::*;

fn one(text: &str) -> Result<Module> {
    parse(&[("unit.sator", text)])
}

fn rejects(text: &str, reason: &str) {
    let err = one(text).unwrap_err();
    assert!(
        err.starts_with("unit.sator:") && err.contains(reason),
        "{err} in {text}"
    );
}

#[test]
fn signatures_support_forward_calls_and_recursive_methods() {
    let m = parse(&[
        (
            "first.sator",
            "kernel def f(n:U32):U32\nif n==0\nreturn 1\nelse\nreturn g(n-1)\nend\nend",
        ),
        ("second.sator", "kernel def g(n:U32):U32\nreturn f(n)\nend"),
    ])
    .unwrap();
    assert_eq!(m.len(), 2);
    assert_eq!(m.functions[1].ret, Ty::U32);
    rejects("kernel def f():U32\nreturn bad()\nend", "unknown kernel");
    rejects(
        "kernel def f(x:U32):U32\nreturn f(1.0)\nend",
        "expected U32",
    );
    rejects("kernel def f(x:U32):U32\nreturn f()\nend", "expects 1");
    rejects("kernel def f(x:U32):U32\nreturn f(x,x)\nend", "too many");
    rejects(
        "kernel def f(a:U32,a:Bool):U32\nreturn 1\nend",
        "duplicate parameter",
    );
    rejects(
        "kernel def f():Unit\nend\nkernel def f():Unit\nend",
        "duplicate method",
    );
    rejects("kernel def len():U32\nreturn 0\nend", "reserved");
    rejects("kernel def f(x:Unit):Unit\nreturn\nend", "result type");
    rejects("kernel def f():Mut(U32)\nend", "cannot return");
    rejects(
        "kernel def f():U32\nif true\nreturn 0\nend\nend",
        "without a return",
    );
    rejects("kernel def f():Unit\nbreak\nend", "outside a loop");
    rejects("kernel def f():Unit\nreturn\nx=1\nend", "unreachable");
    rejects(
        "kernel def f():Unit\nend\nlaw yes()\ntrue\nend",
        "unexpected text",
    );
    assert!(one("").is_err());
}

#[test]
fn lexical_scopes_and_checked_array_updates() {
    one("kernel def update(x:Mut(U32), n:U32):Unit
      for i in 0...n
        if i > 0
          prior = x[i - 1]
          x[i] = prior + x[i]
        else
          x[0] = 1
        end
      end
    end
    kernel def main():U32
      x = buffer(12,0)
      update(x,len_of(12))
      y = buffer(3,4)
      swap(x,y)
      x = buffer(2,0)
      return y[11]
    end
    kernel def len_of(n:U32):U32
      return n
    end")
    .unwrap();
    for (stmt, reason) in [
        ("a = a", "unknown binding"),
        ("a = 1\na = true", "expected U32"),
        ("if true\nx=1\nend\ny=x", "unknown binding"),
        ("for i in 0...5\ni=0\nend", "cannot write"),
        ("x=1\nfor x in 0...10\nend", "shadows"),
        ("for i in 0...3\nend\na=i", "unknown binding"),
        ("x = buffer(2,0)\ny=x", "fresh owned array"),
        ("x = buffer(2,0)\nx=x", "alias"),
        ("x = buffer(2,0)\ny=x[true]", "index must"),
        ("x = buffer(2,0)\nswap(x,x)", "different bindings"),
        ("x = 1\nx[0] = 1", "index requires"),
        ("if 1\nend", "expected Bool"),
    ] {
        rejects(&format!("kernel def f():Unit\n{stmt}\nend"), reason);
    }
}

#[test]
fn array_loans_cover_nested_calls_and_parallel_captures() {
    let prelude = "kernel def write(x:Mut(U32), k:U32):U32\nx[0] = k\nreturn k\nend
    kernel def inspect(x:Array(U32)):U32\nreturn x[0]\nend
    kernel def both(a:Array(U32),b:Mut(U32)):Unit\nb[0]=a[0]\nend
    kernel def read(i:U32,a:Array(U32)):U32\nreturn a[i]\nend
    kernel def change(i:U32,a:Mut(U32)):U32\nreturn write(a,i)\nend
    kernel def root(i:U32):Array(U32)\nreturn buffer(4,i)\nend\n";
    let check =
        |body: &str| format!("{prelude}kernel def f(x:Mut(U32), y:Array(U32)):Unit\n{body}\nend");
    one(&check("both(y,x)\nwrite(x,inspect(y))\nrows=par_map(10,root)\na=inspect(rows[0])\nb=par_sum(4,read,rows[1])")).unwrap();
    for (code, reason) in [
        ("both(x,x)", "conflicting array"),
        ("write(x,x[0])", "exclusively borrowed"),
        ("write(x,inspect(x))", "exclusively borrowed"),
        ("write(y,0)", "shared array"),
        ("x[write(x,0)] = 0", "conflicting array"),
        ("y[0] = 1", "cannot write"),
        ("x=buffer(1,2)", "cannot write"),
        ("a=par_sum(4,read,x)", "cannot capture mutable"),
        ("a=par_map(4,change,x)", "cannot capture mutable"),
        ("a=par_map(4,inspect,x)", "U32 index"),
        ("a=par_sum(4,root)", "must return U32"),
    ] {
        rejects(&check(code), reason);
    }
    rejects(
        "kernel def f(x:Array(U32)):Array(U32)\nreturn x\nend",
        "borrowed array",
    );
    rejects(
        "kernel def f(x:Array(Array(U32))):Array(U32)\nreturn x[0]\nend",
        "borrowed array",
    );
}

#[test]
fn decimal_hexadecimal_and_operators_have_distinct_grammar() {
    let m = one("kernel def f(a:U32):Bool
      x = (a & 0xff) << 1 + 2 * 3
      t = pack(as_float(x), 42, true)
      v = abs(-t.0) + sqrt(2.25)
      return !false && v >= 0.0 || bits(v) == t.1
    end")
    .unwrap();
    let Stmt::Let(_, x) = &m.functions[0].body[0] else {
        panic!()
    };
    let Node::Binary(shift, _, sum) = &x.kind else {
        panic!()
    };
    assert_eq!(shift, "<<");
    assert!(
        matches!(&sum.kind,Node::Binary(op,_,rhs) if op=="+" && matches!(&rhs.kind,Node::Binary(m,_,_) if m=="*"))
    );
    for malformed in [
        "0x",
        "0x1_1",
        "0x100000000",
        "4294967296",
        "1. 0",
        "1 .0",
        "12.3abc",
        "1e10",
        "999999999999999999999999999999999999999999999999.0",
        "1+2.0",
        "1.0 << 1",
        "true + false",
        "0 && 1",
        "false > true",
        "1 | true",
        "1==2==0",
        "pack(1)",
        "pack(1,2).2",
        "pack(buffer(1,2),3)",
        "select(0,1,2)",
        "sqrt(1)",
        "bits(1)",
    ] {
        assert!(
            one(&format!("kernel def f():Unit\nx={malformed}\nend")).is_err(),
            "{malformed}"
        );
    }
}

#[test]
fn inferred_types_and_left_associative_trees_are_bounded() {
    let mut src = String::from("kernel def f():Unit\nx0=0\n");
    for i in 0..12 {
        src += &format!("x{}=pack(x{i},x{i})\n", i + 1);
    }
    rejects(&(src + "end"), "type size or depth");
    let chain = "1+".repeat(20_000);
    rejects(
        &format!("kernel def f():U32\nreturn {chain}1\nend"),
        "tree depth",
    );
    let depth = "(".repeat(300);
    rejects(
        &format!("kernel def f():U32\nreturn {depth}0\nend"),
        "nesting limit",
    );
}
