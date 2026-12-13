module
public import TwoPrimeWindows.MiddleGlobal
public import Mathlib.Tactic.Linarith

/-!
# Sampling with one modulus in every dyadic interval

Row i of this file is row k=i+1 on page 6 of Two Primes and the Middle Third.
The product estimate uses an elementary induction without logarithms.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Schedule

def stepSize (i : ℕ) := (i+1)*((2^(i+1)+i)/(i+1))
def base : ℕ → ℕ
  | 0 => 1
  | i+1 => base i * stepSize i
def start : ℕ → ℕ
  | 0 => 0
  | i+1 => start i + (i+1)

lemma step_bounds (i : ℕ) :
    2^(i+1) ≤ stepSize i ∧ stepSize i ≤ 2^(i+1)+i := by
  have h := Nat.mod_add_div (2^(i+1)+i) (i+1)
  have d := Nat.mod_lt (2^(i+1)+i) (show 0 < i+1 by omega)
  unfold stepSize
  omega

lemma lower (i : ℕ) : 2^start i ≤ base i := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [start,base,pow_add]
    exact Nat.mul_le_mul ih (step_bounds i).1

lemma pos (i) : 0 < base i := lt_of_lt_of_le (by positivity) (lower i)

lemma upper_aux {i} (hi : 4 ≤ i) :
    base i * 2^i + 2*(i+1)*2^start i ≤ 2*2^start i*2^i := by
  induction i,hi using Nat.le_induction with
  | base => decide
  | succ i _ ih =>
    have hr : base i ≤ 2*2^start i := Nat.le_of_mul_le_mul_right
      (show base i * 2^i ≤ 2*2^start i*2^i by omega) (by positivity)
    have hd := Nat.mul_le_mul_right (4*2^i) ih
    have he := Nat.mul_le_mul_left (2*2^i*i) hr
    simp only [base,start,pow_add 2 (start i) (i+1)]
    have hu := Nat.mul_le_mul_right (2^(i+1))
      (Nat.mul_le_mul_left (base i) (step_bounds i).2)
    simp only [pow_succ 2 i] at hu ⊢
    linarith only [hd,he,hu]

lemma upper (i : ℕ) : base i < 2^(start i+1) := by
  by_cases hi : 4 ≤ i
  · have h := upper_aux hi
    rw [pow_succ,mul_comm]
    have hpos : 0 < 2*(i+1)*2^start i := by positivity
    exact Nat.lt_of_mul_lt_mul_right (show base i * 2^i < 2*2^start i*2^i by omega)
  · have hi : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases hi with h|h|h|h <;> subst i <;> decide

theorem cofinal_base : cofinal base := by
  intro m hm
  refine ⟨m,?_⟩
  intro i hi
  induction i,hi using Nat.le_induction with
  | base =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [base]
    exact dvd_trans (dvd_mul_right _ _) (dvd_mul_left (stepSize m) _)
  | succ i _ ih => rw [base]; exact dvd_mul_of_dvd_left ih _

theorem address {i h : ℕ} (_hh : h ≤ i) :
    2^(start i + h) ≤ 2^h*base i ∧ 2^h*base i < 2^(start i+h+1) := by
  rw [show start i+h+1 = h+(start i+1) by omega,add_comm (start i) h,pow_add,pow_add]
  exact ⟨Nat.mul_le_mul_left _ (lower i),Nat.mul_lt_mul_of_pos_left (upper i) (by positivity)⟩

theorem test {x : Profile} : x.avoids base id ↔ ∃! a : ℤ, x.ordinary a := by
  apply global_test cofinal_base pos
  · intro i
    simp only [last,id,base]
    exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (dvd_mul_right _ _)
  · intro i
    have h := (step_bounds i).2
    have hi := i.lt_two_pow_self
    rw [pow_succ] at h
    have h' : 1+stepSize i ≤ 3*2^i := by omega
    simp only [base,last,id]
    simpa [add_mul,mul_add,mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_right (base i) h'

#print axioms address
#print axioms test
end LocalTransfer.Dyadic.Profile.Schedule
