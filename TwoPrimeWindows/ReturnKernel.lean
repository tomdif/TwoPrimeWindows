module
public import TwoPrimeWindows.ReturnWave
public import TwoPrimeWindows.ReturnCarry
public import TwoPrimeWindows.ReturnClasses

/-!
# A nonnegative kernel and its translated sums

The two positivity hypotheses have different roles. The coefficients
give a weighted spectrum. The values imply that translation by a
frequency can never increase its score.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

structure Kernel (d : ℕ) where
  modes : Finset (Frequency d)
  weight : Frequency d → ℝ
  nonneg : ∀ k ∈ modes, 0 ≤ weight k
  value : (Fin d → ℝ) → ℝ
  bounds : ∀ y, 0 ≤ value y ∧ value y ≤ 1
  expansion : ∀ y, ∑ k ∈ modes, (weight k : ℂ) * wave (dot k y) = (value y : ℂ)

variable {d B : ℕ} {x : ℕ → Fin d → ℝ}

@[simp] lemma dot_zero_left (y : Fin d → ℝ) : dot (0 : Frequency d) y = 0 := by
  simp [dot]

@[simp] lemma dot_zero_right (k : Frequency d) : dot k 0 = 0 := by
  simp [dot]

lemma dot_add_right (k : Frequency d) (y z : Fin d → ℝ) :
    dot k (y+z) = dot k y + dot k z := by
  simp [dot,mul_add,sum_add_distrib]

lemma dot_neg_right (k : Frequency d) (y : Fin d → ℝ) :
    dot k (-y) = -(dot k y) := by
  simp [dot,sum_neg_distrib]

namespace Kernel
variable (K : Kernel d)

lemma sum_weights : ∑ k ∈ K.modes, K.weight k = K.value 0 := by
  apply Complex.ofReal_injective
  simpa only [dot_zero_right,wave_zero,mul_one,Complex.ofReal_sum] using K.expansion 0

def spectrum (x : ℕ → Fin d → ℝ) : Spectrum (Frequency d) where
  modes := K.modes
  weight := K.weight
  signal := fun k j => sinSq (dot k (x j))
  nonneg := K.nonneg
  total := K.sum_weights.trans_le (K.bounds _).2
  range := fun _ _ => ⟨sinSq_nonneg _,sinSq_le_one _⟩

def Supported (B : ℕ) := ∀ k ∈ K.modes, ∀ i, |(k i:ℝ)| ≤ B

lemma models (h : K.Supported B) (x : ℕ → Fin d → ℝ) : Models (K.spectrum x) x B :=
  ⟨h,fun _ _ => (sinSq_bounds _).1,fun _ _ => (sinSq_bounds _).2⟩

end Kernel

/-- Finite nonnegative combinations of characters. -/
inductive PositiveSum : (Frequency d → ℂ) → Prop
  | char (y : Fin d → ℝ) : PositiveSum (fun k => wave (dot k y))
  | add {f g} : PositiveSum f → PositiveSum g → PositiveSum (fun k => f k + g k)
  | scale (a : ℝ) (ha : 0 ≤ a) {f} : PositiveSum f → PositiveSum (fun k => a * f k)

namespace PositiveSum

variable {f g : Frequency d → ℂ}

lemma one : PositiveSum (d:=d) (fun _ => (1:ℂ)) := by
  simpa only [dot_zero_right,wave_zero] using char (d:=d) 0

lemma mul_char (hf : PositiveSum f) (z : Fin d → ℝ) :
    PositiveSum (fun k => f k * wave (dot k z)) := by
  induction hf with
  | char y =>
    simpa only [dot_add_right,wave_add] using char (y+z)
  | add _ _ ih ij => simpa only [add_mul] using add ih ij
  | scale a ha _ ih => simpa only [mul_assoc] using scale a ha ih

lemma mul (hf : PositiveSum f) (hg : PositiveSum g) :
    PositiveSum (fun k => f k * g k) := by
  induction hg with
  | char y => exact hf.mul_char y
  | add _ _ ih ij => simpa only [mul_add] using add ih ij
  | scale a ha _ ih =>
    simp only [mul_left_comm _ (a:ℂ)]
    exact scale a ha ih

lemma prod {ι : Type*} (A : Finset ι) (F : ι → Frequency d → ℂ)
    (h : ∀ i, PositiveSum (F i)) : PositiveSum (fun k => ∏ i ∈ A, F i k) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using (one (d:=d))
  | @insert j A hj ih => simpa only [prod_insert hj] using mul (h j) ih

lemma pow (hf : PositiveSum f) (n : ℕ) :
    PositiveSum (fun k => f k ^ n) := by
  induction n with
  | zero => simpa using (one (d:=d))
  | succ n ih => simpa only [pow_succ] using mul ih hf

lemma factor (y : Fin d → ℝ) :
    PositiveSum (fun k => ((1-sinSq (dot k y)/2:ℝ):ℂ)) := by
  simp only [coeff_wave]
  simpa only [dot_neg_right,dot_zero_right] using
    add (scale (3/4) (by norm_num) (char (d:=d) 0))
        (scale (1/8) (by norm_num) (add (char y) (char (-y))))

lemma damping (K : Kernel d) (x : ℕ → Fin d → ℝ) (U : Finset ℕ) (t : ℕ) :
    PositiveSum (fun k => (((K.spectrum x).damping U k ^ t : ℝ):ℂ)) := by
  simp only [Spectrum.damping,Kernel.spectrum,Complex.ofReal_pow,Complex.ofReal_prod]
  exact pow (prod U _ (fun i => factor (x i))) t

lemma shift (hf : PositiveSum f) (K : Kernel d) (l : Frequency d) :
    (∑ k ∈ K.modes, ↑(K.weight k) * f (k-l)).re ≤
    (∑ k ∈ K.modes, ↑(K.weight k) * f k).re := by
  induction hf with
  | char y =>
    simp only [dot_sub,wave_sub,← mul_assoc,← sum_mul,K.expansion]
    rw [Complex.re_ofReal_mul,Complex.ofReal_re]
    apply mul_le_of_le_one_right (K.bounds _).1
    exact (Complex.re_le_norm _).trans (by simp)
  | add _ _ ih ij =>
    simp only [mul_add,sum_add_distrib,Complex.add_re]
    exact add_le_add ih ij
  | scale a ha _ ih =>
    simp only [mul_left_comm (↑(K.weight _)) (a:ℂ),← mul_sum,Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left ih ha

end PositiveSum

/-- Positive values of the kernel imply the shift inequality (3). -/
theorem Kernel.centered (K : Kernel d) (x : ℕ → Fin d → ℝ) :
    (K.spectrum x).Centered := by
  intro U t l
  have h := (PositiveSum.damping K x U t).shift K l
  simp only [← Complex.ofReal_mul,← Complex.ofReal_sum,Complex.ofReal_re] at h
  exact h

end
end TwoPrimeWindows.Returns
