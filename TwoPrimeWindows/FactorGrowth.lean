module
public import TwoPrimeWindows.FactorGap
public import TwoPrimeWindows.FactorPeak

/-!
# The scale of the gap

For m the first permitted step above two the gap is of order b²/m.
The two constants in the bound on the center are attained in the
limit, by the pairs {3,b} and the singletons {b}, respectively.
If m is at least five the centers depend only on m, b and the
presence or absence of doubling.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

variable {A A' : Finset ℕ} {l m h h' b : ℕ}

lemma rate_diagonal (hl : 2 ≤ l) :
    (rate l l-2)*(l:ℝ)^2 = (l:ℝ)-2 := by
  apply mul_right_cancel₀ (rate_den hl l).ne'
  linarith only [congrArg (· * (l:ℝ)^2) (rate_eq hl l),
    congrArg (· * (((l:ℝ)+1)*(l-2:ℝ))) (ratio_step hl)]

lemma rate_floor (hl : 2 ≤ l) (hlm : l ≤ m) :
    (m:ℝ)-2 ≤ (rate l m-2)*(m:ℝ)^2 := by
  have hp : (2:ℝ) ≤ m := by exact_mod_cast hl.trans hlm
  have he : ratio l ≤ (ratio l-1)*(m:ℝ) := by
    exact (ratio_step hl).symm.le.trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hlm) (sub_nonneg.mpr (ratio_one hl)))
  apply le_of_mul_le_mul_right _ (rate_den hl m)
  linarith only [congrArg (· * (m:ℝ)^2) (rate_eq hl m),
    mul_le_mul_of_nonneg_right he (show 0 ≤ ((m:ℝ)+1)*(m-2:ℝ) by
      exact mul_nonneg (by positivity) (by linarith only [hp]))]

lemma rate_cap (hl : 2 ≤ l) (h : ℕ) : (rate l h-2)*h ≤ ratio l := by
  have hp := zero_lt_one.trans_le (ratio_one hl)
  apply le_of_mul_le_mul_right _ (rate_den hl h)
  linarith only [congrArg (· * (h:ℝ)) (rate_eq hl h),
    mul_nonneg hp.le (Nat.cast_nonneg h),sq_nonneg (ratio l)]

lemma rate_by_first (hb : 5 ≤ b) (s : Alphabet A l h b) (f : FirstLarge A m) :
    1/3 ≤ (rate l h-2)*m ∧ (rate l h-2)*m ≤ ratio l := by
  have hm : (3:ℝ) ≤ m := by exact_mod_cast f.above
  constructor
  · apply le_of_mul_le_mul_right _ (show (0:ℝ) < m by linarith only [hm])
    linarith only [rate_floor s.lo (s.bounds m f.mem).1,hm,
      mul_le_mul_of_nonneg_right (s.top m f.mem) (sq_nonneg (m:ℝ))]
  have he : (m:ℝ) ≤ h := by exact_mod_cast f.least h s.best (s.three hb)
  exact (mul_le_mul_of_nonneg_left he
    (sub_nonneg.mpr (rate_low s.lo (s.lo.trans (s.bounds h s.best).1)))).trans
      (rate_cap s.lo _)

theorem gap_scale_center (hb : 5 ≤ b) (s : Alphabet A l h b) (f : FirstLarge A m) :
    (b:ℝ)^2/(9*m) + b/3 ≤ gapCenter l h b ∧ gapCenter l h b ≤ (b:ℝ)^2/m := by
  have hm : (0:ℝ) < m := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 3) f.above
  have hn : (m:ℝ) ≤ b := by exact_mod_cast (s.bounds m f.mem).2
  have hu := rate_by_first hb s f
  have ht := ratio_two s.lo
  unfold gapCenter
  constructor
  · rw [← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hu.1 (sq_nonneg (b:ℝ)),
      mul_le_mul_of_nonneg_right ht (show (0:ℝ) ≤ b*m by positivity)]
  rw [le_div_iff₀ hm]
  linarith only [mul_le_mul_of_nonneg_right hu.2 (sq_nonneg (b:ℝ)),
    mul_le_mul_of_nonneg_right hn
      (mul_nonneg (show 0 ≤ 3-ratio l by linarith only [ht]) (Nat.cast_nonneg b))]

variable (R S : Rule)

/-- All alphabet sizes and any two splitting rules. -/
theorem gap_scale (hb : 5 ≤ b) (s : Alphabet A l h b) (f : FirstLarge A m) :
    (b:ℝ)^2/(9*m) + b/3 - 24 ≤ (H R A b:ℝ) - F S A b ∧
      (H R A b:ℝ) - F S A b < (b:ℝ)^2/m + 18 := by
  have hc := gap_scale_center hb s f
  have hg := gap_window R S hb s s
  constructor <;> linarith only [hg.1,hg.2,hc.1,hc.2]

/-- When all multipliers are at least five the endpoints suffice
also for the prefix cost. -/
theorem large_minimum (hl : 5 ≤ l) (s : Alphabet A l h b) :
    H .modular A b ≤ H .endpoints {l,b} b + 22 := by
  have hh := (s.bounds b s.greatest).1
  obtain ⟨a,ha⟩ := outer_alphabet s.lo hh
  exact same_three _ _ (hl.trans hh) (s.large_minimum hl) (ha.large_minimum hl)

theorem sparse_prefix (hm : 5 ≤ m) (s : Alphabet A l h b) (f : FirstLarge A m)
    (s' : Alphabet A' l h' b) (f' : FirstLarge A' m) :
    H R A b ≤ H S A' b + 22 := by
  have hb := hm.trans (s.bounds m f.mem).2
  exact same_three R S hb (f.peak s hm) (f'.peak s' hm)

theorem sparse_center (hl : 5 ≤ l) (s : Alphabet A l h b) :
    |(H R A b:ℝ) - (2+((l:ℝ)-2)/(l:ℝ)^2)*((b:ℝ)^2/3)| ≤ 11 := by
  have hp : (0:ℝ) < l := by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 5) hl
  have he : rate l l = 2 + ((l:ℝ)-2)/(l:ℝ)^2 := by
    rw [← sub_eq_iff_eq_add',eq_div_iff (by positivity)]
    exact rate_diagonal s.lo
  rw [← he]
  exact prefix_eleven _ (hl.trans (s.bounds b s.greatest).1) (s.large_minimum hl)

theorem two_and_sparse (hm : 5 ≤ m) (s : Alphabet A 2 h b) (f : FirstLarge A m) :
    |(H R A b:ℝ) - (2+2*((m:ℝ)-2)/(m*((m:ℝ)+1)+2))*((b:ℝ)^2/3)| ≤ 11 := by
  simpa only [rate,show ratio 2 = 2 by norm_num [ratio]] using
    prefix_eleven R (hm.trans (s.bounds m f.mem).2) (f.peak s hm)

end Factor.Scalar

end
end TwoPrimeWindows.Returns
