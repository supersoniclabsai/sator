import FloatDigits

/-! Decimal digit passes, most significant digit first. The proofs
    preserve the digit count, include the carry at either end and
    bound every per-digit intermediate below 20. -/
namespace Sator.FloatSource.Decimal

def readDigits : List Nat → Nat
  | [] => 0
  | a :: rest => a * 10^rest.length + readDigits rest

def decimalDigits (xs : List Nat) := ∀ a ∈ xs, a < 10

theorem bounded {xs : List Nat} (h : decimalDigits xs) : readDigits xs < 10^xs.length := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    have ha := h a (by simp)
    have bound := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have mul := Nat.mul_le_mul_right (10^xs.length) (show a ≤ 9 by omega)
    rw [readDigits,List.length_cons,Nat.pow_succ]
    omega

/-- Propagate from the last digit to the first, as in fp_decimal. -/
def twice : List Nat → List Nat × Nat
  | [] => ([],0)
  | a :: rest =>
    let (digits,carry) := twice rest
    let n := 2*a + carry
    (n%10 :: digits,n/10)

theorem twice_ok {xs : List Nat} (h : decimalDigits xs) :
    let (ys,c) := twice xs
    ys.length = xs.length ∧ decimalDigits ys ∧ c < 2 ∧
    readDigits ys + 10^xs.length*c = 2*readDigits xs := by
  induction xs with
  | nil => exact ⟨rfl,by simp [decimalDigits],by decide,rfl⟩
  | cons a xs ih =>
    have ha := h a (by simp)
    have sub := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases t : twice xs with
    | mk ys c =>
      rw [t] at sub
      obtain ⟨len,good,small,eq⟩ := sub
      have safe : 2*a+c < 20 := by omega
      simp only [twice,t,List.length_cons,len]
      refine ⟨trivial,?_,by omega,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | tail
        · omega
        exact good v tail
      simp only [readDigits,len,Nat.pow_succ]
      have rem := congrArg (fun z => z * 10^xs.length) (Nat.mod_add_div (2*a+c) 10)
      grind

/-- Propagate from the first digit to the last, with one incoming bit. -/
def half : List Nat → Nat → List Nat × Nat
  | [],c => ([],c)
  | a :: rest,c =>
    let n := a + c*10
    let (digits,carry) := half rest (n%2)
    (n/2 :: digits,carry)

theorem half_ok {xs : List Nat} (h : decimalDigits xs) (carry : Nat) (bit : carry < 2) :
    let (ys,c) := half xs carry
    ys.length = xs.length ∧ decimalDigits ys ∧ c < 2 ∧
    2*readDigits ys + c = carry*10^xs.length + readDigits xs := by
  induction xs generalizing carry with
  | nil => exact ⟨rfl,by simp [decimalDigits],bit,by simp [readDigits]⟩
  | cons a xs ih =>
    have ha := h a (by simp)
    have safe : a + carry*10 < 20 := by omega
    have sub := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      ((a+carry*10)%2) (by omega)
    cases t : half xs ((a+carry*10)%2) with
    | mk ys c =>
      rw [t] at sub
      obtain ⟨len,good,small,eq⟩ := sub
      simp only [half,t,List.length_cons,len]
      refine ⟨trivial,?_,small,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | tail
        · omega
        exact good v tail
      simp only [readDigits,len,Nat.pow_succ]
      have rem := congrArg (fun z => z * 10^xs.length) (Nat.mod_add_div (a+carry*10) 2)
      grind

theorem twice_step {xs : List Nat} (h : decimalDigits xs) :
    let (ys,c) := twice xs
    ys.length = xs.length ∧ decimalDigits ys ∧
    2*readDigits xs / 10^xs.length = c ∧ 2*readDigits xs % 10^xs.length = readDigits ys := by
  have ok := twice_ok h
  cases step : twice xs with
  | mk ys c =>
    rw [step] at ok
    obtain ⟨len,good,_,eq⟩ := ok
    have small := bounded good
    rw [len] at small
    refine ⟨len,good,?_,?_⟩
    · rw [← eq,Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
          Nat.div_eq_of_lt small,Nat.zero_add]
    · rw [← eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]

theorem half_step {xs : List Nat} (h : decimalDigits xs) :
    let (ys,c) := half xs 0
    ys.length = xs.length ∧ decimalDigits ys ∧
    readDigits xs / 2 = readDigits ys ∧ readDigits xs % 2 = c := by
  have ok := half_ok h 0 (by decide)
  cases step : half xs 0 with
  | mk ys c =>
    rw [step] at ok
    obtain ⟨len,good,small,eq⟩ := ok
    rw [Nat.zero_mul,Nat.zero_add] at eq
    exact ⟨len,good,by omega,by omega⟩

def expand (whole : Nat) (xs : List Nat) : Nat → Nat × List Nat
  | 0 => (whole,xs)
  | k+1 =>
    let (q,ys) := expand whole xs k
    let (zs,c) := twice ys
    (2*q+c,zs)

theorem expand_eq (whole : Nat) {xs : List Nat} (h : decimalDigits xs) (k : Nat) :
    let (q,ys) := expand whole xs k
    ys.length = xs.length ∧ decimalDigits ys ∧
    digits (10^xs.length*whole + readDigits xs) (10^xs.length) k = (q,readDigits ys) := by
  induction k with
  | zero =>
    refine ⟨rfl,h,?_⟩
    rw [digits,Nat.mul_add_div (Nat.pow_pos (by decide)),Nat.mul_add_mod,
        Nat.div_eq_of_lt (bounded h),Nat.mod_eq_of_lt (bounded h),Nat.add_zero]
  | succ k ih =>
    cases run : expand whole xs k with
    | mk q ys =>
      rw [run] at ih
      obtain ⟨len,good,eq⟩ := ih
      have step := twice_step good
      cases t : twice ys with
      | mk zs c =>
        rw [t] at step
        obtain ⟨same,valid,hi,lo⟩ := step
        rw [len] at hi lo
        simp only [expand,run,t,digits,eq,hi,lo]
        exact ⟨same.trans len,valid,trivial⟩

def convertDigits (whole : Nat) (xs : List Nat) (k : Nat) : Option Nat :=
  let (q,ys) := expand whole xs k
  let s := Soft64.shift q
  publish s (trim (window q (readDigits ys) (10^ys.length)) s)

theorem convertDigits_eq (whole : Nat) {xs : List Nat} (h : decimalDigits xs) (k : Nat) :
    convertDigits whole xs k = extract (10^xs.length*whole + readDigits xs) (10^xs.length) k := by
  have ok := expand_eq whole h k
  cases run : expand whole xs k with
  | mk q ys =>
    rw [run] at ok
    simp only [convertDigits,run,extract,ok.2.2,ok.1]

theorem literal_passes (token : String) (direct : Bool) (whole : Nat)
    (xs : List Nat) (h : decimalDigits xs)
    (parsed : decimalParts token direct =
      some (10^xs.length*whole + readDigits xs,xs.length)) :
    decimalLiteral token direct = (convertDigits whole xs 1074).map (.lit 64) := by
  rw [convertDigits_eq _ h,literal_digits _ _ _ _ parsed]

#print axioms twice_ok
#print axioms half_step
#print axioms literal_passes
end Sator.FloatSource.Decimal
