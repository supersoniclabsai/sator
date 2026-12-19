import Core

/-!
The service boundary after the HTTP parser has produced fields. Network
scheduling and deadlines are outside this discrete transition model.
-/
namespace Sator.Backend

open Sator.Core

inductive Method where
  | get | post
  deriving DecidableEq

structure Head where
  bytes : Nat
  fields : Nat
  hosts : Nat
  transfer : Bool
  lengths : List Nat

def frame (verb : Method) (h : Head) : Option Nat := do
  if h.bytes > 8192 ∨ h.fields > 64 ∨ h.hosts ≠ 1 ∨ h.transfer then none else
    match verb, h.lengths with
    | .get, [] | .get, [0] => some 0
    | .post, [n] => if n ≤ 65536 then some n else none
    | _, _ => none

theorem frame_bound (verb : Method) (h : Head) {n : Nat} (ok : frame verb h = some n) :
    h.hosts = 1 ∧ h.transfer = false ∧ h.fields ≤ 64 ∧ h.bytes + n ≤ 73728 ∧
    h.lengths.length ≤ 1 ∧ (verb = .get → n = 0) ∧ (verb = .post → h.lengths = [n]) := by
  unfold frame at ok
  split at ok
  · contradiction
  · rename_i valid
    simp at valid
    split at ok
    · simp at ok
      subst n
      simp_all <;> omega
    · simp at ok
      subst n
      simp_all <;> omega
    · split at ok
      · simp at ok
        subst n
        simp_all <;> omega
      · contradiction
    · contradiction

/-- Exact decimal accumulation. Values above the ABI range fail before a
machine-sized multiplication can wrap. -/
def decimalStep (acc d : Nat) := acc * 10 + d

def accumulate (acc : Nat) : List Nat → Option Nat
  | [] => some acc
  | d :: ds =>
    if d < 10 ∧ decimalStep acc d < 2^32 then accumulate (decimalStep acc d) ds else none

theorem accumulate_bound {ds : List Nat} {acc n : Nat} (start : acc < 2^32)
    (h : accumulate acc ds = some n) :
    n = ds.foldl decimalStep acc ∧ n < 2^32 ∧ ∀ d ∈ ds, d < 10 := by
  induction ds generalizing acc with
  | nil =>
    simp [accumulate] at h
    subst n
    exact ⟨rfl, start, by simp⟩
  | cons d ds ih =>
    rw [accumulate] at h
    split at h
    · rename_i guard
      obtain ⟨eq, bound, digits⟩ := ih guard.2 h
      exact ⟨eq, bound, by simpa [guard.1] using digits⟩
    · contradiction

def decimal (ds : List Nat) : Option W :=
  if ds = [] then none else (accumulate 0 ds).map (BitVec.ofNat 32)

theorem decimal_exact {ds : List Nat} {w : W} (ok : decimal ds = some w) :
    ds ≠ [] ∧ w.toNat = ds.foldl decimalStep 0 ∧ ∀ d ∈ ds, d < 10 := by
  unfold decimal at ok
  split at ok
  · contradiction
  · rename_i nonempty
    cases eq : accumulate 0 ds with
    | none => simp [eq] at ok
    | some n =>
      simp [eq] at ok
      subst w
      obtain ⟨value, bound, digits⟩ := accumulate_bound (by decide) eq
      exact ⟨nonempty, by simpa [Nat.mod_eq_of_lt bound] using value, digits⟩

abbrev Params := List (String × Ty)

inductive Raw where
  | unsigned (digits : List Nat)
  | truth (b : Bool)

abbrev Fields := List (String × Raw)

def decode : Ty → Raw → Option W
  | .word, .unsigned ds => decimal ds
  | .bit, .truth b => some (bit b)
  | _, _ => none

theorem decode_sound {t : Ty} {x : Raw} {w : W} (ok : decode t x = some w) : Well t w := by
  cases t with
  | word => trivial
  | bit =>
    cases x with
    | unsigned => simp [decode] at ok
    | truth b =>
      simp [decode] at ok
      subst w
      exact bit_well b

def lookup [DecidableEq α] (key : α) : List (α × β) → Option β
  | [] => none
  | (k, v) :: rest => if key = k then some v else lookup key rest

theorem lookup_listed [DecidableEq α] {key : α} {v : β} {pairs : List (α × β)}
    (h : lookup key pairs = some v) : (key, v) ∈ pairs := by
  induction pairs with
  | nil => contradiction
  | cons p tail ih =>
    obtain ⟨k, w⟩ := p
    rw [lookup] at h
    split at h
    · rename_i e
      exact List.mem_cons.mpr (.inl (Prod.ext e (Option.some.inj h).symm))
    · exact List.mem_cons.mpr (.inr (ih h))

def ordered (fields : Fields) : Params → Option (List W)
  | [] => some []
  | (name, ty) :: rest => do
    let data ← lookup name fields
    let v ← decode ty data
    let vs ← ordered fields rest
    return v :: vs

theorem ordered_sound {fields : Fields} {params : Params} {args : List W}
    (h : ordered fields params = some args) :
    ArgTypes (params.map Prod.snd) args ∧
      ∀ p ∈ params, p.1 ∈ fields.map Prod.fst := by
  induction params generalizing args with
  | nil =>
    simp [ordered] at h
    subst args
    exact ⟨.nil, by simp⟩
  | cons p ps ih =>
    obtain ⟨name, ty⟩ := p
    simp [ordered, Option.bind_eq_some_iff] at h
    obtain ⟨x, field, v, value, vs, rest, rfl⟩ := h
    obtain ⟨typed, present⟩ := ih rest
    refine ⟨.cons (decode_sound value) typed, ?_⟩
    intro p member
    rcases List.mem_cons.mp member with rfl | m
    · exact List.mem_map.mpr ⟨_, lookup_listed field, rfl⟩
    · exact present p m

def bind (params : Params) (fields : Fields) : Option (List W) :=
  if (fields.map Prod.fst).Nodup ∧ (params.map Prod.fst).Nodup ∧
      (∀ f ∈ fields, f.1 ∈ params.map Prod.fst) then
    ordered fields params
  else none

theorem bind_sound {params : Params} {fields : Fields} {args : List W}
    (h : bind params fields = some args) :
    ArgTypes (params.map Prod.snd) args ∧
    (fields.map Prod.fst).Nodup ∧ (params.map Prod.fst).Nodup ∧
    ∀ name, name ∈ fields.map Prod.fst ↔ name ∈ params.map Prod.fst := by
  unfold bind at h
  split at h
  · rename_i unique
    obtain ⟨typed, found⟩ := ordered_sound h
    refine ⟨typed, unique.1, unique.2.1, ?_⟩
    intro name
    constructor
    · intro m
      obtain ⟨f, hm, rfl⟩ := List.mem_map.mp m
      exact unique.2.2 f hm
    · intro m
      obtain ⟨p, hm, rfl⟩ := List.mem_map.mp m
      exact found p hm
  · contradiction

def context (types : List Ty) : Ctx := fun i => types[i]?
def values (args : List W) : Env := fun i => args[i]?.getD 0

theorem models_args {types : List Ty} {args : List W} (h : ArgTypes types args) :
    Models (context types) (values args) := by
  induction h with
  | nil => intro i t ok; simp [context] at ok
  | cons good _ ih =>
    intro i t ok
    cases i with
    | zero =>
      simp [context] at ok
      subst t
      exact good
    | succ i => exact ih i t ok

structure Handler where
  params : Params
  body : List Inst
  result : Nat
  ret : Ty

def checked (h : Handler) : Prop :=
  ∃ Δ, check (fun _ => none) h.body h.params.length
    (context (h.params.map Prod.snd)) = some Δ ∧ Δ h.result = some h.ret

abbrev Route := Method × String

theorem lookup_unique [DecidableEq α] {key : α} {v : β} {pairs : List (α × β)}
    (unique : (pairs.map Prod.fst).Nodup) (member : (key, v) ∈ pairs) :
    lookup key pairs = some v := by
  induction pairs with
  | nil => contradiction
  | cons kv rest ih =>
    obtain ⟨k, w⟩ := kv
    simp at unique
    rcases List.mem_cons.mp member with e | tail
    · cases e
      simp [lookup]
    · have diff : key ≠ k := by
        intro eq
        subst k
        exact unique.1 v tail
      simp [lookup, diff, ih unique.2 tail]

/-- A nonempty reviewed preamble locks all method, path and name triples.
Order of declaration is irrelevant, but duplicate route keys fail. -/
def routeLock (candidate reviewed : List (Route × String)) : Bool :=
  decide (reviewed ≠ [] ∧ (candidate.map Prod.fst).Nodup ∧ (reviewed.map Prod.fst).Nodup ∧
    (∀ entry ∈ candidate, entry ∈ reviewed) ∧ (∀ entry ∈ reviewed, entry ∈ candidate))

theorem route_lock_sound {candidate reviewed : List (Route × String)}
    (h : routeLock candidate reviewed) (key : Route) (name : String) :
    lookup key candidate = some name ↔ lookup key reviewed = some name := by
  unfold routeLock at h
  obtain ⟨_, uc, ur, cr, rc⟩ := of_decide_eq_true h
  exact ⟨fun eq => lookup_unique ur (cr _ (lookup_listed eq)),
         fun eq => lookup_unique uc (rc _ (lookup_listed eq))⟩

def dispatch (routes : List (Route × Handler)) (key : Route) (fields : Fields) :
    Option (Ty × W) := do
  if (routes.map Prod.fst).Nodup then
    let h ← lookup key routes
    let args ← bind h.params fields
    return (h.ret, execute (fun _ _ => 0) h.body h.params.length (values args) h.result)
  else none

theorem dispatch_sound {routes : List (Route × Handler)} {key : Route} {fields : Fields}
    {t : Ty} {v : W} (valid : ∀ pair ∈ routes, checked pair.2)
    (ok : dispatch routes key fields = some (t, v)) :
    Well t v ∧ (routes.map Prod.fst).Nodup ∧
    ∃ h args, (key, h) ∈ routes ∧ bind h.params fields = some args ∧ h.ret = t := by
  unfold dispatch at ok
  split at ok
  · rename_i unique
    simp [Option.bind_eq_some_iff] at ok
    obtain ⟨h, found, args, typed, rfl, rfl⟩ := ok
    have member := lookup_listed found
    obtain ⟨_, accepts, output⟩ := valid _ member
    have inputs := models_args (bind_sound typed).1
    have empty : Realizes (fun _ => none) (fun _ _ => 0) := by
      intro _ _ _ _ impossible
      contradiction
    exact ⟨valid_output empty h.body inputs accepts output, unique, h, args, member, typed, rfl⟩
  · contradiction

/-- Counts are for admitted connections. Closing admission leaves each
worker free to finish its current operation. A queued request can be dropped. -/
structure Load where
  busy : Nat
  queued : Nat
  closing : Bool

inductive Change (workers : Nat) : Load → Load → Prop where
  | admit : q < workers → Change workers ⟨b, q, false⟩ ⟨b, q+1, false⟩
  | beginWork : b < workers → Change workers ⟨b, q+1, false⟩ ⟨b+1, q, false⟩
  | finish : Change workers ⟨b+1, q, c⟩ ⟨b, q, c⟩
  | drop : Change workers ⟨b, q+1, c⟩ ⟨b, q, c⟩
  | stop : Change workers ⟨b, q, false⟩ ⟨b, q, true⟩

def Bounded (workers : Nat) (s : Load) : Prop := s.busy ≤ workers ∧ s.queued ≤ workers

theorem capacity {workers : Nat} {s s' : Load} (h : Bounded workers s)
    (step : Change workers s s') : Bounded workers s' ∧ s'.busy + s'.queued ≤ workers * 2 := by
  cases step <;> simp [Bounded] at h ⊢ <;> omega

theorem closing_decreases {workers : Nat} {s s' : Load} (h : s.closing = true)
    (step : Change workers s s') :
    s'.closing = true ∧ s'.busy + s'.queued < s.busy + s.queued := by
  cases step <;> simp at h ⊢ <;> assumption

#print axioms frame_bound
#print axioms decimal_exact
#print axioms bind_sound
#print axioms dispatch_sound
#print axioms route_lock_sound
#print axioms capacity
#print axioms closing_decreases

end Sator.Backend
