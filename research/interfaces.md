# Source, HIR and MIR boundaries

Design for the scalar path, to be checked in Lean first. The representation below describes an interface under review. Proofs use a mathematical type and an explicit decoding relation for serialized versions.

## Checked operations

The high-level representation (HIR) resolves names, scopes, imports, calls and laws. Methods have an ordered list of named, typed parameters, a return type, and a topologically ordered sequence of typed definitions with one output index. Parameter ids precede the definitions. Value ids and function ids are zero based. A call names an already resolved function by index. The acyclic pure fragment rejects recursive groups until a recursion rule is established. Bodies may refer to earlier definitions multiple times when their values are copyable. Laws have Boolean result type. User input may never manufacture a proof status.

The mid-level representation (MIR) resolves calls in that fragment and constructs a linear wiring with explicit fan-out, erasure, active pairs and ordered auxiliaries. A reference reducer interprets those interactions. Static scheduling and verified fusion turn the same net into a straight-line sequence for the backends. The machine representation shares the scalar operation vocabulary with HIR, with all calls resolved. This interface supports differential evaluation. An independent validator checks every value use, function signature and acyclicity before executing or generating code.

The following Rust notation fixes the names for integration. All data fields in this internal API are public. These are data types for discussion, with no implementation or examples.

```rust
type Id = usize;
enum Ty { U32, Bool }
enum Op { Add, Sub, Mul, And, Or, Xor, Eq, Ne, Lt, Le, Gt, Ge }
enum Inst {
    Word(u32), Bit(bool), Binary(Op, Id, Id),
    Select(Id, Id, Id), Call(Id, Vec<Id>),
}
struct Function {
    name: String,
    params: Vec<(String, Ty)>,
    ret: Ty,
    body: Vec<Inst>,
    result: Id,
}
struct Program { functions: Vec<Function>, laws: Vec<Function> }
```

Ordered comparisons require U32. Equality and inequality require equal types. Bitwise operators accept two words or two Booleans. True encodes as one. The select operand order is guard, true value, false value. The selected values have equal types. Operands are total in this fragment. No arithmetic on Bool.

## Interface review

* HIR must expose diagnostics for invalid files without executing any code. Keep syntax and span handling distinct from resolved terms. Cap parser nesting and reject duplicate definitions. Distinguish the external reviewed specification from candidate code. Future extensions introduce linear values, effects and type indices as explicit new cases.
* MIR must preserve operand order and handle both a shared input and a discarded input. Do not expand an exponentially large expression tree from a small graph. Limit expansion, track resource consumption and fail explicitly. Distinguish a checked call-free function from the mutable buffers used to build it.
* The emitter must validate even if a module came from assembly. Reject noncanonical Boolean imports before crossing an external boundary. Recheck any serialized object against the same typing rules as the source. No target receives user bytes as an instruction stream.
* Prove each transformation at its own interface. The equal-result theorem spans the chain only when the precondition of every theorem follows from checked facts and all intermediate representations coincide.
