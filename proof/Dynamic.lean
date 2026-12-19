import Core

/-!
Local invariants for the recursive interaction machine.
Node identities include the allocation generation. A layout is fixed during
an edge rewrite. Installing a new layout requires fresh, unused endpoints.
-/
namespace Sator.Dynamic
open Sator.Core

inductive Kind where
  | scalar (ty : Ty)
  | closure
  | tick
  deriving DecidableEq

structure Port where
  node : Nat
  pin : Nat
  deriving DecidableEq

abbrev Layout := Port → Option (Bool × Kind)
abbrev Peers := Port → Option Port

def Opposite (L : Layout) (a b : Port) : Prop :=
  a.node ≠ b.node ∧ ∃ side ty, L a = some (side, ty) ∧ L b = some (!side, ty)

theorem Opposite.symm {L : Layout} {a b : Port} (h : Opposite L a b) : Opposite L b a := by
  obtain ⟨hn, side, ty, ha, hb⟩ := h
  exact ⟨Ne.symm hn, !side, ty, hb, by simpa using ha⟩

def Sound (L : Layout) (w : Peers) : Prop :=
  ∀ a b, w a = some b → w b = some a ∧ Opposite L a b

def link (w : Peers) (a b : Port) : Peers :=
  fun x => if x = a then some b else if x = b then some a else w x

def cut (w : Peers) (a b : Port) : Peers :=
  fun x => if x = a ∨ x = b then none else w x

section Wiring
variable {L : Layout} {w : Peers} {a b c d : Port}

theorem unique_peer (hab : w a = some b) (hac : w a = some c) : b = c :=
  Option.some.inj (hab.symm.trans hac)

theorem link_sound (ok : Sound L w) (fa : w a = none) (fb : w b = none)
    (dual : Opposite L a b) : Sound L (link w a b) := by
  have ab : a ≠ b := fun eq => dual.1 (congrArg Port.node eq)
  intro x y h
  by_cases xa : x = a
  · subst x
    simp [link] at h
    subst y
    exact ⟨by simp [link, Ne.symm ab], dual⟩
  by_cases xb : x = b
  · subst x
    simp [link, xa] at h
    subst y
    exact ⟨by simp [link], dual.symm⟩
  simp [link, xa, xb] at h
  obtain ⟨hy, xy⟩ := ok x y h
  have ya : y ≠ a := by intro eq; subst y; simp [fa] at hy
  have yb : y ≠ b := by intro eq; subst y; simp [fb] at hy
  exact ⟨by simpa [link, ya, yb] using hy, xy⟩

theorem cut_sound (ok : Sound L w) (pair : w a = some b) :
    Sound L (cut w a b) ∧ cut w a b a = none ∧ cut w a b b = none := by
  refine ⟨?_, by simp [cut], by simp [cut]⟩
  intro x y h
  by_cases hx : x = a ∨ x = b
  · simp [cut, hx] at h
  simp only [cut, ite_eq_right hx] at h
  obtain ⟨hy, xy⟩ := ok x y h
  have free : ¬(y = a ∨ y = b) := by
    rintro (rfl | rfl)
    · exact hx (.inr (unique_peer hy pair))
    · exact hx (.inl (unique_peer hy (ok _ _ pair).1))
  exact ⟨by simpa only [cut, ite_eq_right free] using hy, xy⟩

/-- A guard has been consumed and its three auxiliary ports detached.
    Connect the winner to the output and the other producer to an eraser. -/
theorem branch_links (ok : Sound L w)
    (fa : w a = none) (fb : w b = none) (fc : w c = none) (fd : w d = none)
    (ab : Opposite L a b) (cd : Opposite L c d)
    (ca : c ≠ a) (cb : c ≠ b) (da : d ≠ a) (db : d ≠ b) :
    Sound L (link (link w a b) c d) ∧
    link (link w a b) c d a = some b ∧ link (link w a b) c d c = some d := by
  have first := link_sound ok fa fb ab
  have fc' : link w a b c = none := by simp [link, ca, cb, fc]
  have fd' : link w a b d = none := by simp [link, da, db, fd]
  exact ⟨link_sound first fc' fd' cd, by simp [link, Ne.symm ca, Ne.symm da], by simp [link]⟩

def Active (principal : Nat → Nat) (w : Peers) (a b : Port) : Prop :=
  w a = some b ∧ a.pin = principal a.node ∧ b.pin = principal b.node

/-- Two active pairs that start at the same node are the same pair. -/
theorem one_active_partner {principal : Nat → Nat}
    (ab : Active principal w a b) (cd : Active principal w c d) (ac : a.node = c.node) :
    a = c ∧ b = d := by
  have pins : a.pin = c.pin := ab.2.1.trans ((congrArg principal ac).trans cd.2.1.symm)
  have eq : a = c := by cases a; cases c; simp_all
  subst c
  exact ⟨rfl, unique_peer ab.1 cd.1⟩

end Wiring

/-! Checking a template consumes named wires exactly once. -/

abbrev Claims := Nat → Option Kind

def spend : List Nat → Claims → Option Claims
  | [], state => some state
  | i :: rest, state =>
    if state i = none then none else spend rest (put state i none)

theorem spend_exact (ids : List Nat) {before after : Claims}
    (ok : spend ids before = some after) :
    ids.Nodup ∧ (∀ i ∈ ids, before i ≠ none) ∧
    ∀ i, after i = if i ∈ ids then none else before i := by
  induction ids generalizing before with
  | nil =>
    simp [spend] at ok
    subst after
    simp
  | cons a rest ih =>
    by_cases free : before a = none
    · simp [spend, free] at ok
    have step : spend rest (put before a none) = some after := by simpa [spend, free] using ok
    obtain ⟨once, live, residual⟩ := ih step
    have fresh : a ∉ rest := fun h => live a h (by simp [put])
    refine ⟨List.nodup_cons.mpr ⟨fresh, once⟩, ?_, ?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | h
      · exact free
      have ne : i ≠ a := by intro eq; subst i; contradiction
      simpa [put, ne] using live i h
    · intro i
      rw [residual]
      by_cases ia : i = a
      · subst i; simp [put]
      · simp [put, ia]

theorem no_lost_wires {ids : List Nat} {before after : Claims}
    (ok : spend ids before = some after) (empty : ∀ i, after i = none) :
    ids.Nodup ∧ ∀ i, i ∈ ids ↔ before i ≠ none := by
  obtain ⟨once, live, residual⟩ := spend_exact ids ok
  refine ⟨once, fun i => ⟨live i, ?_⟩⟩
  intro has
  by_cases member : i ∈ ids
  · exact member
  have eq := residual i
  rw [empty, ite_eq_right member] at eq
  exact False.elim (has eq.symm)

/-! Values, callable closures and continuations. -/

abbrev Book := Nat → Option (List Kind × Kind)
abbrev Capture := Ty × W
abbrev word := Kind.scalar .word

inductive Atom where
  | number (t : Ty) (w : W)
  | bound (code : Nat) (env : List Capture)
  | tick

def Atom.kind : Atom → Kind
  | .number t _ => .scalar t
  | .bound _ _ => .closure
  | .tick => .tick

def unpack (p : Capture) : Atom := .number p.1 p.2

def Valid (book : Book) : Atom → Prop
  | .number t x => Well t x
  | .bound code env =>
    env.length ≤ 8 ∧ (∀ p ∈ env, Well p.1 p.2) ∧
      book code = some (env.map (fun p => Kind.scalar p.1) ++ [word], word)
  | .tick => True

def Has (book : Book) (x : Atom) (k : Kind) : Prop :=
  x.kind = k ∧ Valid book x

def Ready (book : Book) (code : Nat) (args : List Atom) (out : Kind) : Prop :=
  book code = some (args.map Atom.kind, out) ∧ args.length ≤ 16 ∧ ∀ a ∈ args, Valid book a

def applyFn : Atom → Atom → Option (Nat × List Atom)
  | .bound code env, .number .word x => some (code, env.map unpack ++ [.number .word x])
  | _, _ => none

section Typing
variable {book : Book} {x y : Atom} {t : Kind} {code : Nat} {env : List Capture}

theorem bind_checked (size : env.length ≤ 8) (values : ∀ p ∈ env, Well p.1 p.2)
    (sig : book code = some (env.map (fun p => Kind.scalar p.1) ++ [word], word)) :
    Has book (.bound code env) .closure :=
  ⟨rfl, size, values, sig⟩

theorem apply_checked (hx : Has book x .closure) (hy : Has book y word) :
    ∃ f args, applyFn x y = some (f, args) ∧ Ready book f args word := by
  cases x with
  | bound f caps =>
    obtain ⟨size, valid, sig⟩ := hx.2
    cases y with
    | number ty n =>
      cases ty with
      | bit => simp [Has, Atom.kind, word] at hy
      | word =>
        refine ⟨f, caps.map unpack ++ [.number .word n], rfl, ?_, ?_, ?_⟩
        · simpa [List.map_map, Function.comp_def, Atom.kind, unpack, word] using sig
        · simp; omega
        · intro a ha
          rcases List.mem_append.mp ha with h | h
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
            exact valid p hp
          · obtain rfl := List.mem_singleton.mp h
            exact hy.2
    | bound _ _ | tick => simp [Has, Atom.kind, word] at hy
  | number _ _ | tick => simp [Has, Atom.kind] at hx

theorem typed_parameter {args : List Atom} {out : Kind}
    (ok : Ready book code args out) (h : x ∈ args) : Has book x x.kind :=
  ⟨rfl, ok.2.2 x h⟩

theorem start_call {args : List Atom} {params : List Kind} {out : Kind}
    (sig : book code = some (params, out)) (size : params.length ≤ 16)
    (typed : args.map Atom.kind = params) (valid : ∀ a ∈ args, Valid book a) :
    Ready book code args out := by
  subst params
  exact ⟨sig, by simpa using size, valid⟩

theorem root_scalar {k : Ty} (ok : Has book x (.scalar k)) :
    ∃ v, x = .number k v ∧ Well k v := by
  cases x with
  | tick | bound _ _ => simp [Has, Atom.kind] at ok
  | number t v =>
    have eq : t = k := Kind.scalar.inj ok.1
    subst t
    exact ⟨v, rfl, ok.2⟩

theorem promote_argument {seen pending : List Atom} {out : Kind}
    (ok : Ready book code (seen ++ x :: pending) out) :
    Ready book code ((seen ++ [x]) ++ pending) out ∧
    (seen ++ [x]).length = seen.length + 1 ∧ pending.length < (x :: pending).length := by
  simpa using ok

theorem binary_checked {op : Op} {a b : W} {u v : Ty}
    (result : op.result u = some v)
    (left : Valid book (.number u a)) (right : Valid book (.number u b)) :
    Has book (.number v (op.eval a b)) (.scalar v) :=
  ⟨rfl, Op.preserves result left right⟩

theorem copy_checked (hx : Has book x t) :
    [x, x].map Atom.kind = [t, t] ∧ ∀ v ∈ [x, x], Valid book v := by
  simp [hx.1, hx.2]

theorem erase_checked (hx : Has book x t) :
    [x].map Atom.kind = [t] ∧ [x].tail = [] := by simp [hx.1]

theorem select_checked (guard : Bool) (hx : Has book x t) (hy : Has book y t) :
    Has book (if guard then x else y) t ∧ Has book (if guard then y else x) t := by
  cases guard <;> simp [hx, hy]

end Typing

/-! A lifted conditional evaluates its free arguments and dispatches to
exactly one declaration. The result type does not depend on the guard. -/

def chosen (guard : W) (yes no : Nat) := if guard = 1 then yes else no

theorem branch_checked {book : Book} {guard : W} {yes no : Nat}
    {args : List Atom} {params : List Kind} {out : Kind}
    (validGuard : Well .bit guard)
    (left : book yes = some (params, out)) (right : book no = some (params, out))
    (limit : params.length ≤ 15) (typed : args.map Atom.kind = params)
    (valid : ∀ a ∈ args, Valid book a) :
    Ready book (chosen guard yes no) args out ∧
    ((guard = 1 ∧ chosen guard yes no = yes) ∨ (guard = 0 ∧ chosen guard yes no = no)) ∧
    (Atom.number .bit guard :: args).length ≤ 16 := by
  have selected : book (chosen guard yes no) = some (params, out) := by
    unfold chosen
    split <;> assumption
  refine ⟨start_call selected (by omega) typed valid, ?_, ?_⟩
  · rcases validGuard with rfl | rfl <;> simp [chosen]
  · subst params
    simp at limit ⊢
    omega

def installBranch {σ : Type} (install : Nat → List Atom → σ → Option σ)
    (guard : W) (yes no : Nat) (args : List Atom) (state : σ) :=
  install (chosen guard yes no) args state

theorem branch_single_install {σ : Type} (install : Nat → List Atom → σ → Option σ)
    (guard : W) (yes no : Nat) (args : List Atom) (s : σ) :
    installBranch install guard yes no args s =
      if guard = 1 then install yes args s else install no args s := by
  unfold installBranch chosen
  split <;> rfl

/-! Linearization of a single-assignment source term. Each use of a wire
receives one copy of its value and future demands remain unchanged. -/

def distribute : Nat → Atom → List Atom
  | 0, _ => []
  | 1, x => [x]
  | n + 2, x => x :: distribute (n + 1) x

theorem distribute_spec (count : Nat) (x : Atom) :
    distribute count x = List.replicate count x := by
  induction count with
  | zero => rfl
  | succ count ih =>
    cases count with
    | zero => rfl
    | succ count => exact congrArg (x :: ·) ih

abbrev Leaves := Nat → List Atom

def assign (values : Nat → Atom) (uses : List Nat) : Leaves :=
  fun i => distribute (uses.count i) (values i)

def readLeaf (leaves : Leaves) (id : Nat) : Option (Atom × Leaves) :=
  match leaves id with
  | [] => none
  | x :: rest => some (x, put leaves id rest)

theorem read_next (values : Nat → Atom) (id : Nat) (rest : List Nat) :
    readLeaf (assign values (id :: rest)) id = some (values id, assign values rest) := by
  have per : assign values (id :: rest) id = values id :: assign values rest id := by
    simp [assign, distribute_spec, List.replicate_succ]
  have others : put (assign values (id :: rest)) id (assign values rest id) = assign values rest := by
    funext j
    by_cases same : j = id
    · subst j
      simp [put]
    · simp [put, same, assign, List.count_cons_of_ne (Ne.symm same)]
  simp [readLeaf, per, others]

def readArgs : List Nat → Leaves → Option (List Atom × Leaves)
  | [], leaves => some ([], leaves)
  | i :: rest, leaves => do
    let (x, tail) ← readLeaf leaves i
    let (xs, final) ← readArgs rest tail
    pure (x :: xs, final)

theorem read_order (values : Nat → Atom) (arguments rest : List Nat) :
    readArgs arguments (assign values (arguments ++ rest)) =
      some (arguments.map values, assign values rest) := by
  induction arguments with
  | nil => rfl
  | cons i more ih => simp [readArgs, read_next, ih]

theorem linearization_exact (values : Nat → Atom) (all : List Nat) :
    readArgs all (assign values all) = some (all.map values, fun _ => []) := by
  have empty : assign values [] = fun _ => [] := by funext i; simp [assign, distribute]
  simpa [empty] using read_order values all []

/-! Admission of an expansion and bounded execution, even for cyclic books. -/

theorem install_fits {used capacity required : Nat} (fit : used ≤ capacity)
    (admit : required ≤ capacity - used) : used + required ≤ capacity := by omega

section Steps
variable {σ : Type} (complete : σ → Bool) (step : σ → Option σ)

def drive : Nat → σ → Option (Nat × σ)
  | 0, s => if complete s then some (0, s) else none
  | fuel + 1, s =>
    if complete s then some (0, s)
    else do
      let s' ← step s
      let (n, last) ← drive fuel s'
      pure (n + 1, last)

theorem completed_within (fuel : Nat) {s last : σ} {n : Nat}
    (run : drive complete step fuel s = some (n, last)) :
    n ≤ fuel ∧ complete last = true := by
  induction fuel generalizing s n with
  | zero =>
    by_cases done : complete s
    · simp [drive, done] at run
      obtain ⟨rfl, rfl⟩ := run
      exact ⟨Nat.le_refl _, done⟩
    · simp [drive, done] at run
  | succ k ih =>
    by_cases done : complete s
    · simp [drive, done] at run
      obtain ⟨rfl, rfl⟩ := run
      exact ⟨Nat.zero_le _, done⟩
    cases hs : step s with
    | none => simp [drive, done, hs] at run
    | some next =>
      cases hr : drive complete step k next with
      | none => simp [drive, done, hs, hr] at run
      | some p =>
        obtain ⟨m, endState⟩ := p
        simp [drive, done, hs, hr] at run
        obtain ⟨rfl, rfl⟩ := run
        obtain ⟨bound, finish⟩ := ih hr
        exact ⟨Nat.succ_le_succ bound, finish⟩

end Steps

#print axioms link_sound
#print axioms cut_sound
#print axioms branch_links
#print axioms one_active_partner
#print axioms no_lost_wires
#print axioms bind_checked
#print axioms apply_checked
#print axioms start_call
#print axioms root_scalar
#print axioms copy_checked
#print axioms erase_checked
#print axioms binary_checked
#print axioms promote_argument
#print axioms select_checked
#print axioms branch_checked
#print axioms branch_single_install
#print axioms linearization_exact
#print axioms install_fits
#print axioms completed_within
end Sator.Dynamic
