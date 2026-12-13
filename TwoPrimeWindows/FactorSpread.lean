module
public import TwoPrimeWindows.FactorResolution

/-!
# How many steps can fit one reading?

The two decreasing families satisfy different bounds on the number
of indices in a single observation interval. These inequalities are
also useful when both families occur together.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

namespace Price

variable {i j k b : ℕ} {x : ℝ} {p q : Entry}

lemma fits_difference (hp : Fits b 11 x p) (hq : Fits b 11 x q) :
    (value p - value q)*(b:ℝ)^2 ≤ 66 :=
  (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg (b:ℝ))).trans
    ((shared hp hq).trans (by norm_num))

lemma diag_step (hi : 5 ≤ i) : diagonal (i+1) ≤ diagonal i := by
  obtain ⟨x,hx,he⟩ := exists_nonneg_add_of_le (show (5:ℝ) ≤ i by exact_mod_cast hi)
  unfold diagonal
  push_cast
  rw [← he]
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

lemma diag_mono (hi : 5 ≤ i) (hj : i ≤ j) : diagonal j ≤ diagonal i := by
  induction j, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => exact (diag_step (hi.trans hj)).trans ih

lemma diag_upper (hi : 5 ≤ i) : diagonal i ≤ 1/(i:ℝ) := by
  have hp : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  unfold diagonal
  field_simp
  linarith

lemma doubled_lower (hk : 10 ≤ k) : 2/((k:ℝ)+4) ≤ doubled k := by
  have hp : (10:ℝ) ≤ k := by exact_mod_cast hk
  unfold doubled
  field_simp
  linarith only [hp]

lemma last_floor (b : ℕ) : 2*(b:ℝ)-6 < doubled b*(b:ℝ)^2 := by
  unfold doubled
  field_simp
  linarith only [Nat.cast_nonneg (α:=ℝ) b]

lemma double_spread (hi : 10 ≤ i) :
    66 < (doubled i - doubled (i+33))*((i:ℝ)+33)^2 := by
  obtain ⟨x,hx,he⟩ := exists_nonneg_add_of_le (show (10:ℝ) ≤ i by exact_mod_cast hi)
  unfold doubled
  push_cast
  rw [← he]
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

lemma diag_spread {d : ℕ} (hi : 5 ≤ i) (hd : 33 ≤ d) :
    (d:ℝ) < (diagonal i - diagonal (i+d))*((i:ℝ)+d)^2 := by
  obtain ⟨x,hx,he⟩ := exists_nonneg_add_of_le (show (5:ℝ) ≤ i by exact_mod_cast hi)
  obtain ⟨y,hy,hh⟩ := exists_nonneg_add_of_le (show (33:ℝ) ≤ d by exact_mod_cast hd)
  unfold diagonal
  push_cast
  rw [← he,← hh]
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

lemma short_spread (hi : 5 ≤ i) (hu : i+47 ≤ 144) :
    66 < (diagonal i - diagonal (i+47))*((i:ℝ)+47)^2 := by
  have hh : (5:ℝ) ≤ i := by exact_mod_cast hi
  have he : (i:ℝ) ≤ 97 := by exact_mod_cast (show i ≤ 97 by omega)
  have hn : (0:ℝ) < i := by linarith only [hh]
  unfold diagonal
  push_cast
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr he),hh,he]

lemma extend_bound {a c d : ℝ} (he : (a-c)*(b:ℝ)^2 ≤ 66)
    (ha : d ≤ a) (hc : c ≤ d) (hj : j ≤ b) :
    (a-d)*(j:ℝ)^2 ≤ 66 := by
  have h : (j:ℝ)^2 ≤ (b:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left hj 2
  exact (mul_le_mul (sub_le_sub le_rfl hc) h (sq_nonneg _)
    (sub_nonneg.mpr (hc.trans ha))).trans he

lemma double_length (hi : 10 ≤ i) (hj : j ≤ b)
    (hx : Fits b 11 x (2,i)) (hy : Fits b 11 x (2,j)) : j < i+33 := by
  by_contra! he
  have hh := fits_difference hx hy
  rw [doubled_eq,doubled_eq] at hh
  have ht := extend_bound hh (doubled_mono (by omega : 5 ≤ i) (by omega : i ≤ i+33))
    (doubled_mono (by omega) he) (he.trans hj)
  push_cast at ht
  exact (double_spread hi).not_ge ht

lemma diag_length (hi : 5 ≤ i) (hj : j ≤ b)
    (hx : Fits b 11 x (i,i)) (hy : Fits b 11 x (j,j)) : j < i+66 := by
  by_contra! he
  have hh := fits_difference hx hy
  rw [diagonal_eq (by omega),diagonal_eq (by omega)] at hh
  have ht := extend_bound hh (diag_mono hi (by omega : i ≤ i+66))
    (diag_mono (by omega) he) (he.trans hj)
  have hs := diag_spread hi (by decide : 33 ≤ 66)
  push_cast at ht hs
  exact hs.not_ge ht

lemma short_length (hb : b ≤ 144) (hi : 5 ≤ i) (hj : j ≤ b)
    (hx : Fits b 11 x (i,i)) (hy : Fits b 11 x (j,j)) : j < i+47 := by
  by_contra! he
  have hh := fits_difference hx hy
  rw [diagonal_eq (by omega),diagonal_eq (by omega)] at hh
  have ht := extend_bound hh (diag_mono hi (by omega : i ≤ i+47))
    (diag_mono (by omega) he) (he.trans hj)
  push_cast at ht
  exact (short_spread hi (he.trans (hj.trans hb))).not_ge ht

end Price

end Factor.Scalar

end
end TwoPrimeWindows.Returns
