module
public import TwoPrimeWindows.ReturnPhase
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Characters and the scalar trigonometric estimates

An elementary real parametrization of the unit circle lets us work
directly with finite sums. All comparisons are with distance modulo one.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset Real ComplexConjugate
noncomputable section

def wave (t : ℝ) : ℂ := Complex.exp ((2 * π * t : ℝ) * Complex.I)

lemma wave_add (t u : ℝ) : wave (t+u) = wave t * wave u := by
  simp only [wave,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

@[simp] lemma wave_zero : wave 0 = 1 := by simp [wave]

lemma wave_neg (u : ℝ) : wave (-u) = conj (wave u) := by
  rw [wave,wave,← Complex.exp_conj,map_mul,Complex.conj_ofReal,
    Complex.conj_I,mul_neg,mul_neg,Complex.ofReal_neg,neg_mul]

lemma wave_sub (t u : ℝ) : wave (t-u) = wave t * conj (wave u) := by
  rw [sub_eq_add_neg,wave_add,wave_neg]

lemma wave_nat_mul (t : ℝ) (n : ℕ) : wave (n*t) = wave t ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,wave_add,ih,pow_succ]

lemma wave_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    wave (∑ i ∈ s, f i) = ∏ i ∈ s, wave (f i) := by
  simp only [wave,mul_sum,Complex.ofReal_sum,sum_mul,Complex.exp_sum]

@[simp] lemma norm_wave (t : ℝ) : ‖wave t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma wave_eq_one_iff (t : ℝ) : wave t = 1 ↔ ∃ n : ℤ, t = (n:ℝ) := by
  rw [wave,Complex.exp_eq_one_iff]
  apply exists_congr
  intro n
  rw [← mul_assoc, mul_left_inj' Complex.I_ne_zero,
    ← Complex.ofReal_intCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, Complex.ofReal_inj, mul_comm (n:ℝ)]
  exact mul_right_inj' (by positivity)

@[simp] lemma wave_int (n : ℤ) : wave (n:ℝ) = 1 :=
  (wave_eq_one_iff _).mpr ⟨n,rfl⟩

@[simp] lemma wave_lift (t : ℝ) : wave (lift t) = wave t := by
  simp [lift,wave_sub]

lemma wave_formula (t : ℝ) : wave t =
    ↑(Real.cos (2*π*t)) + ↑(Real.sin (2*π*t)) * Complex.I := by
  rw [wave,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]

lemma wave_re (t : ℝ) : (wave t).re = Real.cos (2*π*t) := by
  rw [wave_formula,Complex.add_re,Complex.mul_I_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

lemma wave_pair (t : ℝ) : wave t + wave (-t) = (2:ℂ) * ↑(Real.cos (2*π*t)) := by
  rw [wave_neg,wave_formula,map_add,map_mul,Complex.conj_ofReal,
    Complex.conj_ofReal,Complex.conj_I]
  ring

lemma wave_half (t : ℝ) : wave (t/2) + wave (-(t/2)) =
    (2:ℂ) * ↑(Real.cos (π*t)) := by
  rw [wave_pair,show 2*π*(t/2) = π*t by ring]

lemma wave_mean (t : ℝ) : (1 + wave t) / 2 = ↑(Real.cos (π*t)) * wave (t/2) := by
  have h := congrArg (fun z => z * wave (t/2)) (wave_half t)
  simp only [add_mul, ← wave_add, neg_add_cancel, wave_zero,
    show t/2+t/2=t by ring] at h
  linear_combination (norm := ring) h / 2

def sinSq (t : ℝ) := Real.sin (π*t) ^ 2

lemma sinSq_nonneg (t : ℝ) : 0 ≤ sinSq t := sq_nonneg _
lemma sinSq_le_one (t : ℝ) : sinSq t ≤ 1 := Real.sin_sq_le_one _

lemma wave_sinSq (t : ℝ) : (wave t).re = 1 - 2*sinSq t := by
  rw [wave_re,mul_assoc,Real.cos_two_mul,sinSq]
  linarith only [Real.sin_sq_add_cos_sq (π*t)]

lemma coeff_wave (t : ℝ) :
    ((1-sinSq t/2 : ℝ) : ℂ) = ↑(3/4:ℝ) * wave 0 + ↑(1/8:ℝ) * (wave t + wave (-t)) := by
  rw [wave_pair,← wave_re,wave_sinSq,wave_zero]
  push_cast
  ring

lemma norm_mean_le (t : ℝ) : ‖(1 + wave t) / 2‖ ≤ 1 - sinSq t / 2 := by
  rw [wave_mean,norm_mul,norm_wave,mul_one,Complex.norm_real,Real.norm_eq_abs,sinSq]
  nlinarith only [sq_nonneg (1 - |Real.cos (π*t)|),sq_abs (Real.cos (π*t)),
    Real.sin_sq_add_cos_sq (π*t)]

lemma at_circleDist (t : ℝ) : (wave t).re = Real.cos (2*π*circleDist t) := by
  rw [← wave_lift t,wave_re,circleDist]
  rcases le_total 0 (lift t) with hp|hn
  · rw [abs_of_nonneg hp]
  rw [abs_of_nonpos hn,mul_neg,Real.cos_neg]

lemma sinSq_dist (t : ℝ) : sinSq t = Real.sin (π*circleDist t) ^ 2 := by
  have h := at_circleDist t
  rw [wave_sinSq,← wave_re,wave_sinSq] at h
  change sinSq t = sinSq (circleDist t)
  linarith only [h]

lemma sinSq_bounds (t : ℝ) :
    4 * circleDist t ^ 2 ≤ sinSq t ∧ sinSq t ≤ 16 * circleDist t ^ 2 := by
  rw [sinSq_dist]
  have h0 := circleDist_nonneg t
  have h1 := Real.le_sin_mul (x:=2*circleDist t) (by positivity)
    (by linarith only [circleDist_max t])
  rw [show π/2*(2*circleDist t) = π*circleDist t by ring] at h1
  have h2 := (Real.sin_le (show 0 ≤ π*circleDist t by positivity)).trans
    (mul_le_mul_of_nonneg_right Real.pi_lt_four.le h0)
  constructor
  · nlinarith only [pow_le_pow_left₀ (by positivity) h1 2]
  nlinarith only [pow_le_pow_left₀ ((by positivity : 0 ≤ 2*circleDist t).trans h1) h2 2]

lemma wave_good {t : ℝ} (h : circleDist t ≤ 1/8) : 2/3 ≤ (wave t).re := by
  rw [at_circleDist]
  have h0 := circleDist_nonneg t
  refine le_trans ?_ (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
    (by linarith only [Real.pi_pos] : π/4 ≤ π) ?_)
  · rw [Real.cos_pi_div_four]
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  nlinarith only [mul_le_mul_of_nonneg_left h Real.pi_pos.le]

end
end TwoPrimeWindows.Returns
