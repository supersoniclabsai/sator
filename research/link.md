# Relocatable scalar net assembly

## What crosses a module boundary

An assembly module keeps calls symbolic until the complete set of providers is available. A symbol and a value port have different scopes. A definition binds one name within the module. A value id belongs only to the current body and can never denote a symbol. The [MLIR symbol table design](https://mlir.llvm.org/docs/SymbolsAndSymbolTables/) separates symbolic references from SSA uses. [ELF symbol binding](https://refspecs.linuxfoundation.org/elf/gabi4+/ch4.symtab.html) permits equal local spellings in different files. The [WebAssembly linking convention](https://github.com/WebAssembly/tool-conventions/blob/main/Linking.md#symbol-table-subsection) keeps local symbols out of the external resolution set. Adopt these distinctions in a scalar object format that retains the typed interaction schedule before specialization.

Version 1 describes a fixed pure, acyclic word and Boolean ABI. A public method supplies a name, ordered argument types and return type. Parameter names aid diagnostics and have no effect on import compatibility. Every imported signature must match exactly, including imports never called. Two providers for a public name are ambiguous even if their bodies match. There are no weak definitions or implicit imports.

A private definition can satisfy references only in its own module. A call to an undeclared symbol fails even if another file exports that spelling. Laws are public obligations with Boolean result type. They have no callable entry and no proof-status field. Neither a body that returns true nor a serialized law grants a proof verdict. The checked obligation set still needs comparison with the independently reviewed specification.

## Text format

A file has the extension `.sasm`. The first non-comment line contains the magic word `sator` and decimal version `1`. Records are line oriented. Ignore spaces and tabs between tokens, LF or CRLF line endings, blank lines and text after `#`. Consume the entire file. The grammar uses braces for repetition and square brackets for optional fields.

```ebnf
unit        = "sator" "1" line { import | definition }
import      = "import" name "(" [ types ] ")" "->" type line
definition  = kind symbol "(" [ parameters ] ")" "->" type line
              { assignment } "return" value line "end" line
kind        = "export" | "private" | "law"
parameters  = name ":" type { "," name ":" type }
types       = type { "," type }
type        = "U32" | "Bool"
assignment  = value "=" instruction line
instruction = "word" decimal | "bit" ("true" | "false")
            | binary value value | "select" value value value
            | "call" symbol "(" [ arguments ] ")"
arguments   = value { "," value }
binary      = "add" | "sub" | "mul" | "and" | "or" | "xor"
            | "eq" | "ne" | "lt" | "le" | "gt" | "ge"
value       = "%" decimal
symbol      = name | "$" decimal
```

Names use ASCII letters or underscore first and then letters, digits or underscore. In a name position an opcode is an ordinary name. The generated `$` spelling is reserved for a private definition and local references to it. A decimal word is unsigned and fits U32. Ports begin with the parameters at zero. Each assignment must define the very next id and use earlier ones. Select reads guard, true arm and false arm in that order. Return must reference a typed definition or parameter. The body describes a scalar net by its scheduled gates. Repeated uses expand to copy agents and a missing use adds an eraser during MIR construction.

## Resolution and evidence

1. Parse each module with bounded byte and record counts. Establish a unique local table of definitions and imports before resolving any call. Check signatures and bodies in that module's environment, including forward references.
2. Collect one entry per export. Enforce public name uniqueness across methods and laws. Assign each definition a fresh global index. Private index identity includes the enclosing module. Only the checked local table can provide the target of a relocation.
3. Resolve imports by exact signature. Rewrite only function references. Local ids, operand order, result and types stay unchanged. Rename private definitions into the generated namespace by final index. Revalidate the combined program and reject cycles spanning modules. Calls to laws and undeclared references remain invalid.
4. Emit one flat linked module by spelling its private names with generated indices. Re-linking the emitted module must reconstruct the same checked program. Module order may change indices while preserving every public result. The linker must never convert a private method into an export.
5. Run the scalar MIR specialization after resolution. Verify that a cross-module literal chain contracts by the same proof as a local chain and that an aliased intermediate survives when still needed.

The formal obligations are disjointness of private symbols and globals, unambiguous local lookup, exact signature matching, preservation of every instruction's inferred type, and equality of execution after substitution of linked function ids. Associative composition applies to disjoint provider sets. Success is defined only after checking every import and the complete call graph. A merger that silently overwrites a duplicate changes its meaning under reordering.

Text decoding, allocation bounds and Rust map updates need tests and their own correspondence evidence beyond these mathematical claims. Include malformed versions, oversized integers, trailing tokens, duplicate names, ambiguous exports, hidden references, conflicting signatures, missing imports, impossible port ids, malformed laws, and cycles in the negative set. Inspect canonical re-emission of every opcode and simultaneous same-spelling private definitions in different modules.
