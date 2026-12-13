module
import Mathlib.Tactic.IntervalCases
public import TwoPrimeWindows.FactorSpread

/-!
# Two families sharing a prefix reading

If 34 diagonal entries fit an observation, the largest index must
be high. Its small coefficient confines every doubled index to the
last nineteen positions. Even one such doubled entry bounds b.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

namespace Price

variable {i j k b : ℕ} {x : ℝ} {p : Entry}

lemma high_index (hi : 5 ≤ i) (hj : i+33 ≤ j)
    (hx : Fits b 11 x (i,i)) (hy : Fits b 11 x (j,j)) :
    2*(b:ℝ) < 3*j := by
  have hh := fits_difference hx hy
  rw [diagonal_eq (by omega),diagonal_eq (by omega)] at hh
  have hm := diag_mono (by omega : 5 ≤ i+33) hj
  have hs := diag_spread hi (by decide : 33 ≤ 33)
  push_cast at hs
  have ht : (b:ℝ)^2 < 2*((i:ℝ)+33)^2 := by
    apply lt_of_mul_lt_mul_left _
      (sub_nonneg.mpr (diag_mono hi (by omega : i ≤ i+33)))
    linarith only [hs,hh,mul_le_mul_of_nonneg_right hm (sq_nonneg (b:ℝ))]
  have he : ((i:ℝ)+33)^2 ≤ (j:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left hj 2
  by_contra! hn
  linarith only [ht,he,sq_nonneg (j:ℝ),
    pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 3*j) hn 2]

lemma shared_window (hi : 5 ≤ i) (hj : i+33 ≤ j) (hk : 10 ≤ k) (hu : k ≤ b)
    (hx : Fits b 11 x (i,i)) (hy : Fits b 11 x (j,j)) (hz : Fits b 11 x (2,k)) :
    b ≤ 144 ∧ b < k+19 := by
  have hp := high_index hi hj hx hy
  have hb : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have he : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hh : diagonal j*(b:ℝ)^2 < 3*b/2 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (diag_upper (i:=j) (by omega))
      (sq_nonneg (b:ℝ)))
    field_simp
    linarith only [hp]
  have hd := fits_difference hz hy
  rw [doubled_eq,diagonal_eq (by omega)] at hd
  have ht : doubled k*(b:ℝ)^2 < 66 + 3*b/2 := by linarith only [hd,hh]
  constructor
  · have hm := mul_le_mul_of_nonneg_right (doubled_mono (by omega : 5 ≤ k) hu)
      (sq_nonneg (b:ℝ))
    exact_mod_cast (show (b:ℝ) ≤ 144 by linarith only [ht,hm,last_floor b])
  have hm := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (doubled_lower hk)
    (sq_nonneg (b:ℝ))) ht
  field_simp at hm
  by_contra! hn
  have hn' : (k:ℝ)+19 ≤ b := by exact_mod_cast hn
  linarith only [hm,sq_nonneg (2*(b:ℝ)-87),hn',
    mul_le_mul_of_nonneg_right hn' hb.le]

/-- The sixteen other entries. -/
def smallEntries : Finset Entry :=
  {(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),
   (3,3),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),
   (4,4),(4,5)}

lemma small_count : smallEntries.card = 16 := by decide

lemma small_value (hp : p ∈ smallEntries) : 1/9 ≤ value p := by
  simp only [smallEntries,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [value,rate,ratio]

lemma small_shared (hb : 32 ≤ b) (hp : p ∈ smallEntries) (hi : 5 ≤ i)
    (hx : Fits b 11 x p) (hy : Fits b 11 x (i,i)) : i ≤ 21 := by
  by_contra! he
  have ht : 22 ≤ (i:ℝ) := by exact_mod_cast (show 22 ≤ i by omega)
  have hr : diagonal i ≤ 1/22 := (diag_upper hi).trans
    (one_div_le_one_div_of_le (by norm_num) ht)
  have hh := fits_difference hx hy
  rw [diagonal_eq (by omega)] at hh
  have hm : 1/9 - 1/22 ≤ value p - diagonal i := sub_le_sub (small_value hp) hr
  have hv : (32:ℝ)^2 ≤ (b:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left hb 2
  linarith only [hh,hv,mul_le_mul_of_nonneg_right hm (sq_nonneg (b:ℝ))]

lemma three_parts (hp : Admitted p) :
    p ∈ smallEntries ∨ (p.1 = 2 ∧ 10 ≤ p.2) ∨ (5 ≤ p.2 ∧ p.1 = p.2) := by
  rcases p with ⟨l,h⟩
  simp only [Admitted] at hp
  simp only
  rcases hp with ⟨rfl,hl⟩|⟨rfl,hl,hh⟩|⟨rfl,hl,hh⟩|⟨hl,rfl⟩
  · rcases le_or_gt 10 h with hh|hh
    · exact Or.inr (Or.inl ⟨rfl,hh⟩)
    left
    interval_cases h <;> decide
  · left; interval_cases h <;> decide
  · left; interval_cases h <;> decide
  exact Or.inr (Or.inr ⟨hl,rfl⟩)

end Price

end Factor.Scalar

end
end TwoPrimeWindows.Returns
