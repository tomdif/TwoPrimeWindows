module
public import TwoPrimeWindows.ReturnKernel

/-!
# The initial Fourier estimate from the subset sums

The lower bound on the score follows by computing one sum two ways.
Count the subsets that return and use the tail bound elsewhere. The proof applies before or after any deletions.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

variable {d D r : ℕ} {x : ℕ → Fin d → ℝ} {I A V : Finset ℕ} {k : Frequency d}

/-- Each nonempty choice fails the strict return test in some coordinate. -/
def Avoids (x : ℕ → Fin d → ℝ) (r : ℕ) (V : Finset ℕ) : Prop :=
  ∀ A ⊆ V, A.Nonempty → ∃ i, 1/(r:ℝ) ≤ circleDist (pointSum x A i)

/-- All choices returning to the open box, including the empty choice
when the radius is positive. -/
def returning (x : ℕ → Fin d → ℝ) (r : ℕ) (I : Finset ℕ) :=
  I.powerset.filter fun A => ∀ i, circleDist (pointSum x A i) < 1/(r:ℝ)

@[simp] lemma mem_returning : A ∈ returning x r I ↔
    A ⊆ I ∧ ∀ i, circleDist (pointSum x A i) < 1/(r:ℝ) := by
  simp only [returning,mem_filter,mem_powerset]

lemma returning_mono (h : I ⊆ V) : returning x r I ⊆ returning x r V := by
  intro A ha
  obtain ⟨ha,hr⟩ := mem_returning.mp ha
  exact mem_returning.mpr ⟨ha.trans h,hr⟩

lemma Avoids.count (ha : Avoids x r V) (hi : I ⊆ V) (hc : D ≤ I.card) :
    2^D * (returning x r I).card ≤ 2^I.card := by
  have hs : returning x r I ⊆ {∅} := by
    intro A hA
    obtain ⟨hA,hr⟩ := mem_returning.mp hA
    rw [mem_singleton]
    by_contra hh
    obtain ⟨i,he⟩ := ha A (hA.trans hi) (nonempty_iff_ne_empty.mpr hh)
    exact he.not_gt (hr i)
  apply (Nat.mul_le_mul_left _ (card_le_card hs)).trans
  rw [card_singleton,mul_one]
  exact Nat.pow_le_pow_right (by decide) hc

/-- Sum of the absolute values of the centered scalar representatives. -/
def variation (x : ℕ → Fin d → ℝ) (I : Finset ℕ) (k : Frequency d) :=
  ∑ j ∈ I, circleDist (dot k (x j))

lemma variation_mono (h : A ⊆ I) (x : ℕ → Fin d → ℝ) (k : Frequency d) :
    variation x A k ≤ variation x I k :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => circleDist_nonneg _)

lemma phase_bound (x : ℕ → Fin d → ℝ) (A : Finset ℕ) (k : Frequency d) :
    circleDist (dot k (pointSum x A)) ≤ variation x A k := by
  rw [dot_sum,← close_iff]
  refine ⟨∑ i ∈ A, ⌊dot k (x i)+1/2⌋,?_⟩
  rw [Int.cast_sum,← sum_sub_distrib]
  exact abs_sum_le_sum_abs ..

def psi (x : ℕ → Fin d → ℝ) (I : Finset ℕ) (k : Frequency d) :=
  ∏ j ∈ I, (1 + wave (dot k (x j))) / 2

lemma sum_wave_subsets (x : ℕ → Fin d → ℝ) (I : Finset ℕ) (k : Frequency d) :
    ∑ A ∈ I.powerset, wave (dot k (pointSum x A)) =
    ((2^I.card:ℝ):ℂ) * psi x I k := by
  simp only [dot_sum,wave_sum,← prod_one_add,psi,prod_div_distrib,prod_const,
    Complex.ofReal_pow,Complex.ofReal_ofNat]
  field_simp

lemma psi_good (h : variation x I k ≤ 1/8) : 2/3 ≤ (psi x I k).re := by
  have hA (A : Finset ℕ) (ha : A ∈ I.powerset) :
      2/3 ≤ (wave (dot k (pointSum x A))).re :=
    wave_good ((phase_bound ..).trans ((variation_mono (mem_powerset.mp ha) _ _).trans h))
  have hs := sum_le_sum hA
  rw [sum_const,nsmul_eq_mul,card_powerset,← Complex.re_sum,sum_wave_subsets,
    Complex.re_ofReal_mul] at hs
  push_cast at hs
  exact le_of_mul_le_mul_left hs (by positivity)

namespace Kernel
variable (K : Kernel d)

/-- Concentration outside the box, and the weight at the origin. -/
structure Localized (D r : ℕ) : Prop where
  tail : ∀ y : Fin d → ℝ, (∃ i, 1/(r:ℝ) ≤ circleDist (y i)) → K.value y ≤ (1/2:ℝ)^D
  mem : 0 ∈ K.modes
  center : 64 * (1/2:ℝ)^D ≤ K.weight 0

def good (x : ℕ → Fin d → ℝ) (I : Finset ℕ) :=
  K.modes.filter fun k => variation x I k ≤ 1/8

def reserve (x : ℕ → Fin d → ℝ) (I : Finset ℕ) := ∑ k ∈ K.good x I, K.weight k

lemma reserve_le (x : ℕ → Fin d → ℝ) (I : Finset ℕ) : K.reserve x I ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun k hk _ => K.nonneg k hk)).trans (K.spectrum x).total

lemma reserve_mono (h : A ⊆ I) (x : ℕ → Fin d → ℝ) : K.reserve x I ≤ K.reserve x A := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun k hk _ => K.nonneg k (mem_filter.mp hk).1)
  intro k hk
  obtain ⟨hm,hh⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨hm,(variation_mono h x k).trans hh⟩

lemma reserve_min (hl : K.Localized D r) (x : ℕ → Fin d → ℝ) (I : Finset ℕ) :
    64 * (1/2:ℝ)^D ≤ K.reserve x I := by
  have hz : circleDist 0 = 0 := by
    rw [circleDist,lift_unique 0 (by norm_num) (by norm_num)]
    norm_num
  have h0 : 0 ∈ K.good x I := mem_filter.mpr ⟨hl.mem,by simp [variation,hz]⟩
  exact hl.center.trans (single_le_sum (f:=K.weight)
    (fun k hk => K.nonneg k (mem_filter.mp hk).1) h0)

lemma psi_le (x : ℕ → Fin d → ℝ) (I : Finset ℕ) (k : Frequency d) :
    ‖psi x I k‖ ≤ (K.spectrum x).damping I k := by
  rw [psi,norm_prod]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => norm_mean_le _)

lemma mean_identity (x : ℕ → Fin d → ℝ) (I : Finset ℕ) :
    ∑ A ∈ I.powerset, K.value (pointSum x A) =
    (2:ℝ)^I.card * ∑ k ∈ K.modes, K.weight k * (psi x I k).re := by
  have hs : (↑(∑ A ∈ I.powerset, K.value (pointSum x A)) : ℂ) =
      ↑((2:ℝ)^I.card) * ∑ k ∈ K.modes, (K.weight k:ℂ) * psi x I k := by
    rw [Complex.ofReal_sum]
    simp only [← K.expansion]
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro k _
    rw [← mul_sum,sum_wave_subsets,mul_left_comm]
  simpa only [Complex.ofReal_re,Complex.re_ofReal_mul,Complex.re_sum]
    using congrArg Complex.re hs

/-- The mean can be small even when many subsets return. -/
lemma upper_mean_count (hl : K.Localized D r)
    (h : 2^D * (returning x r I).card ≤ 2^I.card) :
    ∑ k ∈ K.modes, K.weight k * (psi x I k).re ≤ 2 * (1/2:ℝ)^D := by
  let P := fun A => ∀ i, circleDist (pointSum x A i) < 1/(r:ℝ)
  have hA (A : Finset ℕ) (_ : A ∈ I.powerset) :
      K.value (pointSum x A) ≤ (if P A then 1 else 0) + (1/2:ℝ)^D := by
    split
    · exact (K.bounds _).2.trans (le_add_of_nonneg_right (by positivity))
    next hn =>
      unfold P at hn
      push Not at hn
      exact (hl.tail _ hn).trans_eq (zero_add _).symm
  have hs := sum_le_sum hA
  rw [K.mean_identity,sum_add_distrib,← sum_filter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,mul_one,card_powerset] at hs
  simp only [Nat.cast_pow,Nat.cast_ofNat] at hs
  have hh : ((I.powerset.filter P).card:ℝ) ≤ (2:ℝ)^I.card * (1/2:ℝ)^D := by
    rw [div_pow,one_pow,mul_one_div,le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast h
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^I.card by positivity)
  linarith only [hs,hh]

lemma upper_mean (hl : K.Localized D r) (ha : Avoids x r V)
    (hi : I ⊆ V) (hc : D ≤ I.card) :
    ∑ k ∈ K.modes, K.weight k * (psi x I k).re ≤ 2 * (1/2:ℝ)^D := by
  exact K.upper_mean_count hl (ha.count hi hc)

lemma two_scores (x : ℕ → Fin d → ℝ) (I : Finset ℕ) :
    (4/3:ℝ) * K.reserve x I ≤ (K.spectrum x).score I 1 +
    ∑ k ∈ K.modes, K.weight k * (psi x I k).re := by
  let S := K.spectrum x
  have hu (k : Frequency d) : |(psi x I k).re| ≤ S.damping I k :=
    (Complex.abs_re_le_norm _).trans (K.psi_le x I k)
  change (4/3:ℝ) * (∑ k ∈ K.good x I, K.weight k) ≤
    (∑ k ∈ K.modes, K.weight k * S.damping I k ^ 1) + _
  simp only [pow_one,← sum_add_distrib,← mul_add,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show K.good x I ⊆ K.modes from filter_subset ..) ?_)
  · refine sum_le_sum fun k hk => ?_
    obtain ⟨hm,hg⟩ := mem_filter.mp hk
    rw [mul_comm (4/3:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (K.nonneg k hm)
    linarith only [psi_good hg,(abs_le.mp (hu k)).2]
  · intro k hk _
    apply mul_nonneg (K.nonneg k hk)
    linarith only [(abs_le.mp (hu k)).1]

/-- The initial score bound (4). -/
theorem start_count (hl : K.Localized D r)
    (h : 2^D * (returning x r I).card ≤ 2^I.card) :
    6 * K.reserve x I / 5 < (K.spectrum x).score I 1 := by
  linarith only [K.two_scores x I, K.upper_mean_count hl h, K.reserve_min hl x I,
    show 0 < (1/2:ℝ)^D by positivity]

theorem regular_count (hl : K.Localized D r)
    (h : 2^D * (returning x r I).card ≤ 2^I.card) {C : Finset ℕ} (hC : C ⊆ I) {E : ℝ} (he : 30 ≤ E)
    (low : ∀ k ∈ K.modes, (K.spectrum x).energy C k ≤ E → variation x I k ≤ 1/8) :
    (K.spectrum x).Regular I C D (K.reserve x I) E := by
  refine ⟨hC,he,?_,?_,(K.start_count hl h).le⟩
  · linarith only [K.reserve_min hl x I,show 0 < (1/2:ℝ)^D by positivity]
  · apply sum_le_sum_of_subset_of_nonneg _ (fun k hk _ => K.nonneg k (mem_filter.mp hk).1)
    intro k hk
    obtain ⟨hm,hlow⟩ := (K.spectrum x).mem_low.mp hk
    exact mem_filter.mpr ⟨hm,low k hm hlow⟩

/-- The initial score bound (4). -/
theorem start (hl : K.Localized D r) (ha : Avoids x r V)
    (hi : I ⊆ V) (hc : D ≤ I.card) :
    6 * K.reserve x I / 5 < (K.spectrum x).score I 1 := by
  exact K.start_count hl (ha.count hi hc)

theorem regular (hl : K.Localized D r) (ha : Avoids x r V)
    (hi : I ⊆ V) (hc : D ≤ I.card) {C : Finset ℕ} (hC : C ⊆ I) {E : ℝ} (he : 30 ≤ E)
    (low : ∀ k ∈ K.modes, (K.spectrum x).energy C k ≤ E → variation x I k ≤ 1/8) :
    (K.spectrum x).Regular I C D (K.reserve x I) E := by
  exact K.regular_count hl (ha.count hi hc) hC he low

end Kernel

end
end TwoPrimeWindows.Returns
