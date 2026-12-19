import FloatSlots

namespace Sator.FloatSource.Slots
open Machine Machine.Formula Binary64

def cell (x y : Bits) : Cell → Value
  | .word => .word 0
  | .empty => .double 0
  | .ready e => .double (value x y e)

def stack (x y : Bits) (s : State) : Stack := s.stack.map (fun e => .double (value x y e))

theorem load (fs : Array Func) (ls : Array Value) (i n : Nat) (v : Value)
    (st : Stack) (tail : List Ins) (h : ls[i]? = some v) :
    executeFrom fs 512 st (n+1) ls (.read i::tail) = executeFrom fs 512 (v::st) n ls tail := by
  rw [executeFrom,executeFrom]
  simp only [List.forIn_cons,h]
  rfl

theorem store (fs : Array Func) (ls : Array Value) (i n : Nat) (v old : Bits)
    (st : Stack) (tail : List Ins) (h : ls[i]? = some (.double old)) :
    executeFrom fs 512 (.double v::st) (n+1) ls (.write i::tail) =
      executeFrom fs 512 st n (ls.setIfInBounds i (.double v)) tail := by
  rw [executeFrom,executeFrom]
  simp only [List.forIn_cons,h]
  rfl

theorem one {s t : State} {c : Cmd} (h : step s c = some t)
    (fs : Array Func) (x y : Bits) (tail : List Ins) (n : Nat) :
    executeFrom fs 512 (stack x y s) (n+1) (s.cells.map (cell x y)) (c.wasm::tail) =
      executeFrom fs 512 (stack x y t) n (t.cells.map (cell x y)) tail := by
  cases c with
  | load i =>
    rw [step] at h
    split at h
    · rename_i v found
      cases h
      exact load fs _ i n (.double (value x y v)) _ _ (by rw [Array.getElem?_map,found]; rfl)
    contradiction
  | store i =>
    rw [step] at h
    split at h
    · rename_i v st
      split at h
      · rename_i valid
        cases h
        simp only [stack,st,List.map_cons,List.map_nil,Array.map_setIfInBounds]
        exact store fs _ i n _ 0 _ _ (by rw [Array.getElem?_map,valid.2]; rfl)
      contradiction
    contradiction
  | lit v =>
    cases h
    rw [executeFrom,executeFrom]
    simp only [List.forIn_cons]
    rfl
  | unary op =>
    rw [step] at h
    split at h
    · rename_i v rest st
      cases h
      simp only [stack,st,List.map_cons]
      rw [executeFrom,executeFrom]
      simp only [List.forIn_cons]
      cases op <;> rfl
    contradiction
  | binary op =>
    rw [step] at h
    split at h
    · rename_i r l rest st
      cases h
      simp only [stack,st,List.map_cons]
      rw [executeFrom,executeFrom]
      simp only [List.forIn_cons]
      cases op <;> rfl
    contradiction

theorem published (fs : Array Func) (ls : Array Value) (z : Bits) (n : Nat)
    (h : ls[2]? = some (.double 0)) :
    (executeFrom fs 512 [.double z] (n+7) ls Extrema.publish).map (fun p => p.2.2) =
      some [.double (observe z)] := by
  have bound := (Array.getElem?_eq_some_iff.mp h).choose
  have saved : (ls.setIfInBounds 2 (.double z))[2]? = some (.double z) := by simp [bound]
  rw [Extrema.publish,store _ _ _ _ _ _ _ _ h,load _ _ _ _ _ _ _ saved]
  have push (s : Stack) (k : Nat) (a : Array Value) (tail : List Ins) :
      executeFrom fs 512 s (k+1) a (.literal (.double canonical)::tail) =
        executeFrom fs 512 (.double canonical::s) k a tail := by
    rw [executeFrom,executeFrom]
    simp only [List.forIn_cons]
    rfl
  rw [push,load _ _ _ _ _ _ _ saved,load _ _ _ _ _ _ _ saved,← Primitive.finish_ok]
  rfl

theorem execute_ok {s : State} {ops : List Cmd} {e : Expr} (ok : run ops s = some e)
    (fs : Array Func) (x y : Bits) (n : Nat) :
    (executeFrom fs 512 (stack x y s) (n+7+ops.length) (s.cells.map (cell x y)) (code ops)).map
      (fun p => p.2.2) = some [.double (observe (value x y e))] := by
  induction ops generalizing s with
  | nil =>
    rw [run] at ok
    split at ok
    · rename_i v last
      split at ok
      · rename_i free
        cases ok
        simp only [stack,last,List.map_cons,List.map_nil]
        exact published fs _ _ _ (by rw [Array.getElem?_map,free]; rfl)
      contradiction
    contradiction
  | cons c ops ih =>
    rw [run] at ok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨t,stepOk,_,_,rest⟩ := ok
    rw [List.length_cons,← Nat.add_assoc,code,List.map_cons,List.cons_append,one stepOk]
    exact ih rest

theorem initial (n : Nat) (ops : List Cmd) (x y : Bits) :
    (start n).cells.map (cell x y) =
      ([Value.double x,.double y] ++ (method n ops).locals).toArray := by
  simp only [start,List.map_toArray,List.map_append,List.map_replicate]
  rfl

theorem file_run {name : String} {web : WasmBytes.Data} {accept : Nat → List Cmd → Bool}
    {e : Expr} (ok : check name web accept e) (x y : Bits) :
    runModule web name [x.toNat,y.toNat] = some (.double (observe (value x y e))) := by
  obtain ⟨m,n,ops,decoded,chosen,_,bound,ran,_⟩ := layout ok
  have out := execute_ok ran m.functions x y (1999993-ops.length)
  rw [show 1999993-ops.length+7+ops.length = 2000000 by omega,initial n ops] at out
  obtain ⟨⟨k,ls,st⟩,actual,eq⟩ := Option.map_eq_some_iff.mp out
  change st = _ at eq
  subst st
  change Machine.execute m.functions 512 2000000
    ([Value.double x,.double y] ++ (method n ops).locals).toArray (code ops) = _ at actual
  simp [method] at actual
  simp [runModule,decoded,chosen,method,Primitive.input_ok,actual,Value.ty,guard]

#print axioms file_run
end Sator.FloatSource.Slots
