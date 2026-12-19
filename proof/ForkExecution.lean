import Fork
import RecursiveGpu

/-!
The CPU and device plans use the same ordered call tree. A lane can yield
between activations. No task may be replayed when the account is refilled.
-/
namespace Sator.ForkExecution
open RecursiveGpu

variable {Q α : Type}

theorem cut_and_run (p : Plan Q) (depth cut : Nat) (root : Q)
    (answer : Answer)
    (complete : layered p (serial p depth) cut root = some answer) :
    ∀ rest stack, Run p (.enter root :: rest) stack rest (answer :: stack) answer.ticks := by
  rw [cut_exact] at complete
  exact stack_exact p complete

theorem resume (p : Plan Q)
    {before middle after : List (RecursiveGpu.Task Q)}
    {input parked output : List Answer} {first last : Nat}
    (stopped : Run p before input middle parked first)
    (resumed : Run p middle parked after output last) :
    Run p before input after output (first + last) :=
  .chain stopped resumed

theorem account (costs : List Nat) (budget returned : Nat)
    (ok : debit costs budget = some returned) :
    returned ≤ budget ∧ budget - returned = costs.sum := by
  rw [debits_exact] at ok
  omega

theorem checkpoint {first rest : List Nat} {budget returned added left : Nat}
    (started : debit first budget = some returned)
    (later : debit rest (returned + added) = some left) :
    debit (first ++ rest) (budget + added) = some left := by
  rw [debits_exact] at *
  rw [List.sum_append]
  omega

theorem split {balance count : Nat} (credit : Nat) (fits : credit ≤ balance/count) :
    count*credit ≤ balance := by
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_right _ fits) (Nat.div_mul_le_self _ _)

theorem recovered (spent : List Nat) (assigned available : Nat)
    (bounds : ∀ n ∈ spent, n ≤ assigned)
    (fit : spent.length * assigned ≤ available) :
    spent.sum ≤ available ∧ available - spent.sum + spent.sum = available := by
  have h : spent.sum ≤ spent.length * assigned := by
    clear fit
    induction spent with
    | nil => simp
    | cons x xs ih =>
      have lt := bounds x (by simp)
      have tail := ih (fun n hn => bounds n (List.mem_cons_of_mem x hn))
      simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
      omega
  omega

theorem share_progress (balance workers charge : Nat)
    (positive : workers > 0) (can : workers*charge ≤ balance) :
    charge ≤ balance/workers :=
  (Nat.le_div_iff_mul_le positive).mpr (by rwa [Nat.mul_comm])

theorem exact_limit (p : Plan Q) (root : Q) (depth cut : Nat) (answer : Answer)
    (ready : layered p (serial p depth) cut root = some answer)
    (tally : List Nat) (sum : tally.sum = answer.ticks) (budget left : Nat)
    (ok : debit (1 :: tally) budget = some left) :
    serial p (depth+cut) root = some answer ∧ answer.ticks+1+left = budget := by
  rw [cut_exact] at ready
  rw [debits_exact, List.sum_cons, sum] at ok
  exact ⟨ready, by omega⟩

theorem charge_fails (need remaining : Nat) (short : remaining < need) (rest : List Nat) :
    debit (need :: rest) remaining = none := by simp [debit, Nat.not_le.mpr short]

theorem fail_closed {f : Q → Option Answer} (before after : List Q) (q : Q)
    (missing : f q = none) : gather f (before ++ q :: after) = none := by
  induction before with
  | nil => exact child_failure f q after missing
  | cons x xs ih =>
    rw [List.cons_append, gather]
    cases f x <;> simp [ih]

theorem equal_nodes (limit held lanes : Nat) (ok : held ≤ limit) :
    let per := (limit-held)/lanes
    held + lanes*per ≤ limit ∧ 2*held + lanes*(2*per) ≤ 2*limit := by
  dsimp only
  have a := split_nodes limit held lanes ok
  rw [Nat.mul_comm _ lanes] at a
  rw [show lanes*(2*((limit-held)/lanes)) = 2*(lanes*((limit-held)/lanes)) by
    rw [← Nat.mul_assoc, Nat.mul_comm lanes 2, Nat.mul_assoc]]
  omega

theorem stack_bound (capacity : Nat) (depth : Nat) (used : Nat) (cost : Nat) (width : Nat)
    (depth_ok : depth ≤ used) (width_ok : width ≤ 2*cost)
    (positive : 0 < cost) (room : used+cost ≤ capacity) :
    depth+1 ≤ capacity ∧ 2*used+width ≤ 2*capacity ∧
    (used+cost)-cost = used := by omega

theorem reclaim_words (words : List α) (child : List α) :
    (words ++ child).take words.length = words := List.take_left

theorem enqueue (base count atIndex width : Nat) (room : base+count ≤ width)
    (active : atIndex < count) :
    base ≤ base+atIndex ∧ base+atIndex < width :=
  fresh_children base count width atIndex room active

theorem no_alias (left right : Nat) (site : Nat) (count : Nat)
    (order : left+count ≤ right) (valid : site < count) (other : Nat) :
    left+site ≠ right+other := distinct_ranges order valid

theorem team_limit (limit jobs : Nat) (positive : limit > 0)
    (present : jobs > 0) (width : jobs ≤ 16) :
    let workers := min limit jobs
    0 < workers ∧ workers ≤ limit ∧ workers ≤ jobs ∧ workers-1 ≤ 15 := by
  dsimp only
  omega

theorem disjoint_lanes (n groups : Nat) (i j : Nat) (a b : Nat)
    (inA : a < groups) (inB : b < groups)
    (same : i*groups+a = j*groups+b) (live : i*groups+a < n) :
    i = j ∧ a = b ∧ j*groups+b < n := by
  obtain ⟨eq, slot⟩ := lane_isolation inA inB same
  exact ⟨eq, slot, same ▸ live⟩

theorem bounded_open (depth width : Nat) (layers : depth ≤ 24) (frontier : width ≤ 16) :
    depth * width ≤ 384 := Nat.mul_le_mul layers frontier

#print axioms cut_and_run
#print axioms resume
#print axioms account
#print axioms checkpoint
#print axioms split
#print axioms recovered
#print axioms share_progress
#print axioms exact_limit
#print axioms charge_fails
#print axioms fail_closed
#print axioms equal_nodes
#print axioms stack_bound
#print axioms reclaim_words
#print axioms enqueue
#print axioms no_alias
#print axioms team_limit
#print axioms disjoint_lanes
#print axioms bounded_open
end Sator.ForkExecution
