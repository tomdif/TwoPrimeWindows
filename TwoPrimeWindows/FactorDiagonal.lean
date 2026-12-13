module
public import TwoPrimeWindows.FactorIsolation

/-!
# Comparing the coefficients when doubling is known

Once the minimum is known to be two or known to be larger, the
closest remaining family at large cutoffs is the diagonal one.
Its consecutive differences decrease and have quadratic decay.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

namespace Price

variable {T i j : ℕ} {p q : Entry}

def jointGap (T : ℕ) := diagonal (T-1) - diagonal T

lemma joint_succ (i : ℕ) : jointGap (i+1) = diagonal i - diagonal (i+1) := rfl

lemma joint_formula (ht : 9 ≤ T) :
    jointGap T = ((T:ℝ)^2-5*T+2)/(((T:ℝ)-1)^2*(T:ℝ)^2) := by
  have hp : (1:ℝ) < T := by exact_mod_cast (show 1 < T by omega)
  have hh : (0:ℝ) < T := zero_lt_one.trans hp
  have := sub_pos.mpr hp
  unfold jointGap diagonal
  rw [Nat.cast_sub (by omega),Nat.cast_one]
  field_simp
  ring

lemma joint_lo (ht : 9 ≤ T) : apart T ≤ jointGap T := by
  cases T with
  | zero => omega
  | succ t => exact diagonal_step (by omega)

lemma joint_hi (ht : 9 ≤ T) : jointGap T ≤ 1/(T:ℝ)^2 := by
  have hp : (9:ℝ) ≤ T := by exact_mod_cast ht
  have hh : (0:ℝ) < T := by linarith only [hp]
  have he : (0:ℝ) < T-1 := by linarith only [hp]
  rw [joint_formula ht]
  field_simp
  linarith only [hp]

lemma joint_pos (ht : 9 ≤ T) : 0 < jointGap T := by
  have hp : 0 < T := by omega
  exact lt_of_lt_of_le (by unfold apart; positivity) (joint_lo ht)

lemma joint_step (hi : 8 ≤ i) : jointGap (i+2) ≤ jointGap (i+1) := by
  have hh : (8:ℝ) ≤ i := by exact_mod_cast hi
  obtain ⟨x,hx,he⟩ := exists_nonneg_add_of_le hh
  rw [joint_succ,joint_succ]
  unfold diagonal
  push_cast
  rw [← he]
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

lemma joint_mono (hi : 8 ≤ i) (ht : i+1 ≤ T) : jointGap T ≤ jointGap (i+1) := by
  induction T, ht using Nat.le_induction with
  | base => exact le_rfl
  | succ t ht ih =>
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    exact (joint_step (by omega)).trans ih

lemma doubled_sharp (hi : 17 ≤ i) :
    1/((i:ℝ)+1)^2 ≤ doubled i - doubled (i+1) := by
  have hh : (17:ℝ) ≤ i := by exact_mod_cast hi
  obtain ⟨x,hx,he⟩ := exists_nonneg_add_of_le hh
  unfold doubled
  rw [Nat.cast_add,Nat.cast_one,← he]
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

lemma doubled_gap (hi : 17 ≤ i) (hj : i < j) (ht : j ≤ T) :
    jointGap T ≤ value (2,i) - value (2,j) := by
  rw [doubled_eq,doubled_eq]
  have hv : ((i:ℝ)+1)^2 ≤ (T:ℝ)^2 := by
    exact_mod_cast Nat.pow_le_pow_left (show i+1 ≤ T by omega) 2
  have hr := (joint_hi (T:=T) (by omega)).trans
    (one_div_le_one_div_of_le (by positivity) hv)
  linarith only [hr,doubled_sharp hi,doubled_mono (i:=i+1) (j:=j) (by omega) hj]

lemma diagonal_gap (hi : 8 ≤ i) (hj : i < j) (ht : j ≤ T) :
    jointGap T ≤ value (i,i) - value (j,j) := by
  rw [diagonal_eq (by omega),diagonal_eq (by omega)]
  have hr := joint_mono hi (show i+1 ≤ T by omega)
  rw [joint_succ] at hr
  linarith only [hr,diagonal_mono (i:=i+1) (j:=j) (by omega) hj]

lemma initial_separation (hp : Initial p) (hq : Admitted q) (ha : ¬Initial q) :
    1/6713 ≤ value p - value q := by
  linarith only [at_least hp,(outside_upper hq ha).2]

lemma initial_keys (hp : Initial p) (hq : Initial q) (ha : key p ≠ key q) :
    1/6713 ≤ |value p - value q| := by
  have ht : p.2 ≤ 16 := by unfold Initial at hp; omega
  have hu : q.2 ≤ 16 := by unfold Initial at hq; omega
  have hh := (initial_values hp hq ht hu).resolve_left (fun e => ha e.1)
  simpa only [headGap_late (by decide : 16 ≤ 16)] using hh.2

end Price

end Factor.Scalar

end
end TwoPrimeWindows.Returns
