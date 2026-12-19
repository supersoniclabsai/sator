import FloatEval

/-! Reconstruct the typed tree and the exact native Rust translation unit.
    The trusted runtime prelude comes from the reviewer's installation. -/
namespace Sator.FloatSource

def rustTy : Nat → String
  | 64 => "f64"
  | 32 => "u32"
  | _ => "bool"

def callText (name : String) (xs : List String) := name ++ "(" ++ String.intercalate "," xs ++ ")"

def ir : Term → String
  | .lit w n => s!"{w}:{n}"
  | .var w v => s!"{w}:${v}"
  | .unary w op a => callText s!"{w}:{op}" [ir a]
  | .binary w op a b => callText s!"{w}:{op}" [ir a, ir b]
  | .apply w op args => callText s!"{w}:{op}" (args.map ir)
  | .call w id args => callText s!"{w}:@{id}" (args.map ir)

def treeIR : Tree → String
  | .ret e => "return " ++ ir e ++ "\n"
  | .bind key e rest => key ++ "=" ++ ir e ++ "\n" ++ treeIR rest
  | .branch c a b => "if " ++ ir c ++ "\n" ++ treeIR a ++ "else\n" ++ treeIR b ++ "end\n"

def schedule (entry : String) (p : Program) : String :=
  "SATOR binary64 1 " ++ entry ++ "\n" ++ String.join (p.defs.map fun f =>
    let args := f.decl.args.map fun (v,w) => v ++ ":" ++ toString w
    callText f.decl.name args ++ ":" ++ toString f.decl.ret ++ "\n" ++ treeIR f.body ++ "end\n")

def binaryRust (w : Nat) (op x y : String) : String :=
  let simple := s!"({x} {op} {y})"
  if w != 32 then simple else
    match op with
    | "+" => s!"({x}).wrapping_add({y})"
    | "-" => s!"({x}).wrapping_sub({y})"
    | "*" => s!"({x}).wrapping_mul({y})"
    | "<<" => s!"({x}).wrapping_shl({y})"
    | ">>" => s!"({x}).wrapping_shr({y})"
    | "/" => s!"({x}).checked_div({y}).expect(\"zero divisor\")"
    | "%" => s!"({x}).checked_rem({y}).expect(\"zero divisor\")"
    | _ => simple

def builtinRust (w : Nat) (op : String) (args : List String) : String :=
  match op, args with
  | "double", [x] => s!"({x} as f64)"
  | "word", [x] => s!"({x} as u32)"
  | "U32", [x] | "F64", [x] => s!"(({x}) as {rustTy w})"
  | "as_double", [lo,hi] => s!"f64::from_bits(({lo} as u64) | (({hi} as u64) << 32))"
  | "bits_lo", [x] => s!"(bits64({x}) as u32)"
  | "bits_hi", [x] => s!"((bits64({x}) >> 32) as u32)"
  | "abs", [x] | "sqrt", [x] => s!"({x}).{op}()"
  | "min", [a,b] | "max", [a,b] =>
    if w == 64 then s!"{op}imum({a},{b})" else s!"std::cmp::{op}({a},{b})"
  | "select", [c,x,y] => "(if " ++ c ++ " { " ++ x ++ " } else { " ++ y ++ " })"
  | _, _ => "unsupported"

def leaf : Term → Bool
  | .var .. | .lit .. => true
  | .unary _ _ x => leaf x
  | .binary _ _ x y => leaf x && leaf y
  | .apply _ _ args => args.all leaf
  | .call .. => false

def direct (owner : Nat) : Term → Bool
  | .call _ id args => id == owner && args.all leaf
  | _ => false

def join (left right op : String) : String :=
  "({ let (st_l,st_r) = if branch_budget() > 1 { fork_join(|| " ++ left ++ ", || " ++
    right ++ ") } else { (" ++ left ++ "," ++ right ++ ") }; " ++ op ++ " })"

def rust (owner : Nat) : Term → String
  | .lit 0 n => if n == 0 then "false" else "true"
  | .lit 32 n => s!"{n}u32"
  | .lit _ n => s!"f64::from_bits({n}u64)"
  | .var _ v => "v_" ++ v
  | .unary w op a =>
    if w == 32 then s!"({rust owner a}).wrapping_neg()" else s!"({op}{rust owner a})"
  | .binary _ op a b =>
    let l := rust owner a
    let r := rust owner b
    if op != "&&" && op != "||" && direct owner a && direct owner b then
      join l r (binaryRust a.ty op "st_l" "st_r")
    else binaryRust a.ty op l r
  | .apply w op args =>
    let xs := args.map (rust owner)
    match args, xs with
    | [a,b], [l,r] =>
      if (op == "min" || op == "max") && direct owner a && direct owner b then
        join l r (builtinRust w op ["st_l","st_r"])
      else builtinRust w op xs
    | _, _ => builtinRust w op xs
  | .call _ id args => callText s!"f{id}" (args.map (rust owner))

def blockRust (id : Nat) : Tree → String
  | .ret e => "return " ++ rust id e ++ ";\n"
  | .bind key e rest => "let mut v_" ++ key ++ " = " ++ rust id e ++ ";\n" ++ blockRust id rest
  | .branch c a b => "if " ++ rust id c ++ " {\n" ++ blockRust id a ++
    "} else {\n" ++ blockRust id b ++ "}\n"

def methodRust (f : Function) (id : Nat) : String :=
  let args := f.decl.args.map fun (v,w) => s!"mut v_{v}: {rustTy w}"
  "\nfn " ++ callText s!"f{id}" args ++ " -> " ++ rustTy f.decl.ret ++ " {\n" ++
    blockRust id f.body ++ "}\n"

def inputRust (w : Nat) : String :=
  if w == 0 then
    "match arg(&mut input)?.as_str() { \"0\" => false, \"1\" => true, _ => return Err(\"expected 0 or 1\") }"
  else
    s!"arg(&mut input)?.parse::<{rustTy w}>().map_err(|_| \"invalid {(rustTy w).toUpper}\")?"

def driverRust (f : Function) (id : Nat) : String :=
  let args := f.decl.args.zipIdx.map fun ((_,w),k) => s!"let a{k} = {inputRust w};\n"
  let names := f.decl.args.zipIdx.map fun (_,k) => s!"a{k}"
  let value := if f.decl.ret == 0 then "(v as u32)" else "v"
  "fn run() -> Result<String,&'static str> {\nlet mut input = std::env::args_os().skip(1);\n" ++
    String.join args ++ "if input.next().is_some() {return Err(\"extra kernel input\");}\n" ++
    "let _=WORKERS.set(workers()?);\nlet v = " ++ callText s!"f{id}" names ++ ";\nOk(" ++
    value ++ ".to_string())\n}\n"

def artifact (runtime : String) (p : Program) (f : Function) (id : Nat) : String :=
  "#![forbid(unsafe_code)]\n#![allow(unused_mut, unused_variables, unused_assignments, dead_code, unused_parens, non_snake_case, unused_comparisons, unconditional_recursion)]\n" ++
  runtime ++ String.join (p.defs.zipIdx.map (fun (g,k) => methodRust g k)) ++ driverRust f id

end Sator.FloatSource
