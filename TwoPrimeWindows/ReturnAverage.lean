module
public import TwoPrimeWindows.ReturnTrig

/-!
# Averaging short translates of the cosine power

The numerator uses a difference of two shifts. Each Fourier
coefficient is multiplied by a squared norm, preserving its sign.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset ComplexConjugate
noncomputable section

namespace Trig
variable {B Q M r : ℕ} {t : ℝ}

def normFactor (B Q M : ℕ) : ℝ := (M:ℝ) * ((Q:ℝ)*coeff B 0)

def partialWave (Q M : ℕ) (k : ℤ) := ∑ i ∈ range M, wave (k*((i:ℝ)/Q))

def weight (B Q M : ℕ) (k : ℤ) : ℝ :=
  coeff B k * ‖partialWave Q M k‖^2 / normFactor B Q M

def average (B Q M : ℕ) (t : ℝ) : ℝ :=
  (∑ j ∈ range M, ∑ i ∈ range M,
    phi B (t + ((i:ℝ)/Q - (j:ℝ)/Q))) / normFactor B Q M

lemma normFactor_pos (h : B < Q) (hm : 0 < M) : 0 < normFactor B Q M :=
  mul_pos (by positivity) (zero_lt_one.trans_le (norm_lower h))

lemma weight_nonneg (h : B < Q) (hm : 0 < M) (k : ℤ) : 0 ≤ weight B Q M k :=
  div_nonneg (mul_nonneg (coeff_nonneg ..) (sq_nonneg _)) (normFactor_pos h hm).le

lemma weight_zero (h : B < Q) (hm : 0 < M) : weight B Q M 0 = (M:ℝ) / Q := by
  have hn := normFactor_pos h hm
  have hq : 0 < (Q:ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hw : partialWave Q M 0 = M := by simp [partialWave]
  rw [weight,hw,Complex.norm_natCast]
  apply (div_eq_div_iff hn.ne' hq.ne').mpr
  unfold normFactor
  ring

lemma average_bounds (h : B < Q) (hm : 0 < M) (hle : M ≤ Q) (t : ℝ) :
    0 ≤ average B Q M t ∧ average B Q M t ≤ 1 := by
  have hn := normFactor_pos h hm
  rw [average]
  constructor
  · exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg
      fun _ _ => phi_nonneg ..) hn.le
  rw [div_le_one hn]
  have hj (j : ℕ) : (∑ i ∈ range M, phi B (t + ((i:ℝ)/Q - (j:ℝ)/Q))) ≤
      (Q:ℝ)*coeff B 0 := by
    simp only [show ∀ i : ℕ, t + ((i:ℝ)/Q - (j:ℝ)/Q) =
      t - (j:ℝ)/Q + (i:ℝ)/Q by intro i; ring]
    rw [← complete_grid h (t-(j:ℝ)/Q)]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hle) (fun _ _ _ => phi_nonneg ..)
  simpa only [normFactor,sum_const,card_range,nsmul_eq_mul]
    using sum_le_sum (s:=range M) (fun j _ => hj j)

lemma avg_term (Q M : ℕ) (k : ℤ) (t : ℝ) :
    (∑ j ∈ range M, ∑ i ∈ range M,
      wave ((k:ℝ)*(t + ((i:ℝ)/Q - (j:ℝ)/Q)))) =
      (‖partialWave Q M k‖^2:ℝ) * wave (k*t) := by
  simp only [mul_add,mul_sub,wave_add,wave_sub,← mul_sum,← sum_mul]
  rw [← map_sum]
  change wave ((k:ℝ)*t) * (partialWave Q M k * conj (partialWave Q M k)) = _
  rw [Complex.mul_conj,
    Complex.normSq_eq_norm_sq,mul_comm]

lemma expansion (B Q M : ℕ) (t : ℝ) :
    (average B Q M t : ℂ) = ∑ k ∈ band B, ↑(weight B Q M k) * wave (k*t) := by
  rw [average,Complex.ofReal_div]
  simp only [Complex.ofReal_sum,phi_expansion]
  conv_lhs =>
    arg 1
    enter [2,j]
    rw [sum_comm]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun k _ => ?_
  simp only [← mul_sum]
  rw [avg_term,weight,Complex.ofReal_div,Complex.ofReal_mul]
  ring

end Trig

end
end TwoPrimeWindows.Returns
