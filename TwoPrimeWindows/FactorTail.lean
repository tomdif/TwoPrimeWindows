module
public import TwoPrimeWindows.FactorModes

/-!
# The two infinite families

For m at least eight the diagonal value lies between the doubled
values at indices 2m+1 and 2m+2. The upper gap has cubic decay.
All other pairs have an explicit quadratic separation.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

namespace Price

def doubled (k : ℕ) := 2*((k:ℝ)-2)/((k:ℝ)^2+k+2)

def diagonal (m : ℕ) := ((m:ℝ)-2)/(m:ℝ)^2

def near (m : ℕ) :=
  (8*(m:ℝ)+8)/((m:ℝ)^2*(4*(m:ℝ)^2+6*m+4))

def apart (T : ℕ) := 1 / (2*(T:ℝ)^2)

variable {i j k m T : ℕ}

lemma doubled_eq (k : ℕ) : value (2,k) = doubled k := by
  simp only [value,rate,show ratio 2 = 2 by norm_num [ratio],add_sub_cancel_left,doubled]
  ring

lemma diagonal_eq (hm : 2 ≤ m) : value (m,m) = diagonal m := by
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [value,diagonal,eq_div_iff (by positivity)]
  exact rate_diagonal hm

lemma doubled_mono (hi : 5 ≤ i) (hj : i ≤ j) : doubled j ≤ doubled i := by
  rw [← doubled_eq,← doubled_eq]
  exact sub_le_sub (rate_down (l:=2) le_rfl hi hj) le_rfl

lemma apart_mono (hi : 0 < i) (hj : i ≤ j) : apart j ≤ apart i := by
  have hp : (0:ℝ) < i := by exact_mod_cast hi
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.pow_le_pow_left hj 2) (by norm_num))

lemma doubled_step (hi : 17 ≤ i) : apart i ≤ doubled i - doubled (i+1) := by
  have hh : (17:ℝ) ≤ i := by exact_mod_cast hi
  obtain ⟨x,hx,he⟩ := exists_nonneg_add_of_le hh
  unfold doubled apart
  rw [Nat.cast_add,Nat.cast_one,← he]
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

lemma diagonal_step (hi : 8 ≤ i) : apart (i+1) ≤ diagonal i - diagonal (i+1) := by
  have hh : (8:ℝ) ≤ i := by exact_mod_cast hi
  obtain ⟨x,hx,he⟩ := exists_nonneg_add_of_le hh
  unfold diagonal apart
  rw [Nat.cast_add,Nat.cast_one,← he]
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

lemma diagonal_mono (hi : 8 ≤ i) (hj : i ≤ j) : diagonal j ≤ diagonal i := by
  induction j, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    have ht : 0 ≤ apart (j+1) := by unfold apart; positivity
    linarith only [diagonal_step (hi.trans hj),ih,ht]

lemma twice (hm : 8 ≤ m) : apart m ≤ doubled (2*m) - diagonal m := by
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  unfold doubled diagonal apart
  push_cast
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

lemma next_twice (hm : 10 ≤ m) : apart (2*m+2) ≤ diagonal m - doubled (2*m+2) := by
  have hh : (10:ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨x,hx,he⟩ := exists_nonneg_add_of_le hh
  unfold doubled diagonal apart
  push_cast
  rw [← he]
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

lemma exact_near (hm : 8 ≤ m) : doubled (2*m+1) - diagonal m = near m := by
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  unfold doubled diagonal near
  push_cast
  field_simp
  ring

lemma near_pos (hm : 0 < m) : 0 < near m := by unfold near; positivity

lemma near_mono (hi : 1 ≤ i) (hj : i ≤ j) : near j ≤ near i := by
  have hp : (0:ℝ) < i := by exact_mod_cast hi
  have he : (i:ℝ) ≤ j := by exact_mod_cast hj
  obtain ⟨x,hx,h⟩ := exists_nonneg_add_of_le he
  unfold near
  rw [← h]
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

lemma near_bounds (hm : 8 ≤ m) : 1/(m:ℝ)^3 ≤ near m ∧ near m ≤ 2/(m:ℝ)^3 := by
  have hh : (8:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  unfold near
  constructor <;> field_simp <;> nlinarith only [hh]

end Price

end Factor.Scalar

end
end TwoPrimeWindows.Returns
