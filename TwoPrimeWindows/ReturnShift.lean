module
public import TwoPrimeWindows.ReturnWide

/-!
# Subset sums with a prescribed shift

A positive Fourier estimate can hold uniformly for a whole family
of shifts. We will use this freedom to choose the positions before
either the outside word or the target sum is specified.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset Real
noncomputable section

variable {d r D : ℕ} {x : ℕ → Fin d → ℝ} {I J A C : Finset ℕ}
    {k : Frequency d} {y : Fin d → ℝ}

def matchesAt (x : ℕ → Fin d → ℝ) (r : ℕ) (J : Finset ℕ) (y : Fin d → ℝ) :=
  J.powerset.filter fun A => ∀ i, circleDist (y i + pointSum x A i) < 1/(r:ℝ)

@[simp] lemma mem_matchesAt : A ∈ matchesAt x r J y ↔
    A ⊆ J ∧ ∀ i, circleDist (y i + pointSum x A i) < 1/(r:ℝ) := by
  simp only [matchesAt,mem_filter,mem_powerset]

lemma wave_margin {t : ℝ} (h : circleDist t ≤ 1/1000 + 1/8) :
    2/3 ≤ (wave t).re := by
  rw [wave_sinSq,sinSq_dist]
  have hx : 0 ≤ π * circleDist t := mul_nonneg pi_pos.le (circleDist_nonneg _)
  have hu : π * circleDist t ≤ 2/5 :=
    (mul_le_mul pi_lt_d2.le h (circleDist_nonneg _) (by norm_num)).trans (by norm_num)
  have hs : |sin (π * circleDist t)| ≤ 2/5 := abs_sin_le_abs.trans (by rwa [abs_of_nonneg hx])
  have hw := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at hw
  linarith only [hw]

lemma sum_diff (x : ℕ → Fin d → ℝ) (A C : Finset ℕ) :
    pointSum x A - pointSum x C = pointSum x (A \ C) - pointSum x (C \ A) := by
  funext i
  simp only [Pi.sub_apply,pointSum]
  have hs (U V : Finset ℕ) : (∑ a ∈ U \ V, x a i) + ∑ a ∈ U ∩ V, x a i =
      ∑ a ∈ U, x a i := by
    rw [show U \ V = U \ (U ∩ V) by ext; simp]
    exact sum_sdiff inter_subset_left
  have he := hs C A
  rw [inter_comm C A] at he
  linarith only [he,hs A C]

lemma phase_difference (ha : A ⊆ I) (hc : C ⊆ I) :
    circleDist (dot k (pointSum x A - pointSum x C)) ≤ variation x I k := by
  rw [sum_diff,sub_eq_add_neg,dot_add_right,dot_neg_right,← sub_eq_add_neg,← close_iff]
  have hh := (close_iff.mpr (phase_bound x (A \ C) k)).sub
    (close_iff.mpr (phase_bound x (C \ A) k))
  have hd : Disjoint (A \ C) (C \ A) := by rw [disjoint_left]; simp; grind
  have hs : (A \ C) ∪ (C \ A) ⊆ I :=
    union_subset (sdiff_subset.trans ha) (sdiff_subset.trans hc)
  rw [close_iff]
  apply (close_iff.mp hh).trans
  rw [variation,variation,← sum_union hd]
  exact variation_mono hs x k

def shifted (x : ℕ → Fin d → ℝ) (J : Finset ℕ) (y : Fin d → ℝ) (k : Frequency d) :=
  wave (dot k y) * psi x J k

lemma shifted_sum (x : ℕ → Fin d → ℝ) (J : Finset ℕ) (y : Fin d → ℝ) (k : Frequency d) :
    ∑ A ∈ J.powerset, wave (dot k (y + pointSum x A)) =
    ((2^J.card:ℝ):ℂ) * shifted x J y k := by
  simp only [dot_add_right,wave_add,← mul_sum,sum_wave_subsets,shifted,mul_left_comm]

lemma shifted_good (hv : ∀ A ⊆ J, circleDist (dot k (y+pointSum x A)) ≤ 1/1000+1/8) :
    2/3 ≤ (shifted x J y k).re := by
  have hA (A : Finset ℕ) (ha : A ∈ J.powerset) :
      2/3 ≤ (wave (dot k (y+pointSum x A))).re := wave_margin (hv A (mem_powerset.mp ha))
  have hs := sum_le_sum hA
  rw [sum_const,nsmul_eq_mul,card_powerset,← Complex.re_sum,shifted_sum,
    Complex.re_ofReal_mul] at hs
  push_cast at hs
  exact le_of_mul_le_mul_left hs (by positivity)

namespace Kernel
variable (K : Kernel d)
lemma shifted_identity (x : ℕ → Fin d → ℝ) (I : Finset ℕ) (y : Fin d → ℝ) :
    ∑ A ∈ I.powerset, K.value (y + pointSum x A) =
    (2:ℝ)^I.card * ∑ k ∈ K.modes, K.weight k * (shifted x I y k).re := by
  have hs : (↑(∑ A ∈ I.powerset, K.value (y + pointSum x A)) : ℂ) =
      ↑((2:ℝ)^I.card) * ∑ k ∈ K.modes, (K.weight k:ℂ) * shifted x I y k := by
    rw [Complex.ofReal_sum]
    simp only [← K.expansion]
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro k _
    rw [← mul_sum,shifted_sum,mul_left_comm]
  simpa only [Complex.ofReal_re,Complex.re_ofReal_mul,Complex.re_sum]
    using congrArg Complex.re hs

/-- The mean can be small even when many subsets return. -/
lemma shifted_upper (hl : K.Localized D r)
    (h : 2^D * (matchesAt x r I y).card ≤ 2^I.card) :
    ∑ k ∈ K.modes, K.weight k * (shifted x I y k).re ≤ 2 * (1/2:ℝ)^D := by
  let P := fun A => ∀ i, circleDist ((y + pointSum x A) i) < 1/(r:ℝ)
  have hA (A : Finset ℕ) (_ : A ∈ I.powerset) :
      K.value (y + pointSum x A) ≤ (if P A then 1 else 0) + (1/2:ℝ)^D := by
    split
    · exact (K.bounds _).2.trans (le_add_of_nonneg_right (by positivity))
    next hn =>
      unfold P at hn
      push Not at hn
      exact (hl.tail _ hn).trans_eq (zero_add _).symm
  have hs := sum_le_sum hA
  rw [K.shifted_identity,sum_add_distrib,← sum_filter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,mul_one,card_powerset] at hs
  simp only [Nat.cast_pow,Nat.cast_ofNat] at hs
  have hh : ((I.powerset.filter P).card:ℝ) ≤ (2:ℝ)^I.card * (1/2:ℝ)^D := by
    rw [div_pow,one_pow,mul_one_div,le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast h
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^I.card by positivity)
  linarith only [hs,hh]

lemma shifted_scores (I J : Finset ℕ) (x : ℕ → Fin d → ℝ) (y : Fin d → ℝ)
    (hv : ∀ k ∈ K.good x I, ∀ A ⊆ J, circleDist (dot k (y + pointSum x A)) ≤ 1/1000+1/8) :
    (4/3:ℝ) * K.reserve x I ≤ (K.spectrum x).score J 1 +
    ∑ k ∈ K.modes, K.weight k * (shifted x J y k).re := by
  let S := K.spectrum x
  have hu (k : Frequency d) : |(shifted x J y k).re| ≤ S.damping J k :=
    (Complex.abs_re_le_norm _).trans (by simpa only [shifted,norm_mul,norm_wave,one_mul] using
      (K.psi_le x J k : ‖psi x J k‖ ≤ S.damping J k))
  change (4/3:ℝ) * (∑ k ∈ K.good x I, K.weight k) ≤
    (∑ k ∈ K.modes, K.weight k * S.damping J k ^ 1) + _
  simp only [pow_one,← sum_add_distrib,← mul_add,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show K.good x I ⊆ K.modes from filter_subset ..) ?_)
  · refine sum_le_sum fun k hk => ?_
    obtain ⟨hm,hg⟩ := mem_filter.mp hk
    rw [mul_comm (4/3:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (K.nonneg k hm)
    linarith only [shifted_good (hv k (mem_filter.mpr ⟨hm,hg⟩)),(abs_le.mp (hu k)).2]
  · intro k hk _
    apply mul_nonneg (K.nonneg k hk)
    linarith only [(abs_le.mp (hu k)).1]

/-- The number of solutions with a prescribed shift, using only the
score on J and the reserve on the larger input I. -/
theorem shifted_many (hl : K.Localized D r)
    (hc : (K.spectrum x).score J 1 ≤ 5*K.reserve x I/4 + (1/2:ℝ)^D)
    (hv : ∀ k ∈ K.good x I, ∀ A ⊆ J, circleDist (dot k (y + pointSum x A)) ≤ 1/1000+1/8) :
    2^J.card < 2^D * (matchesAt x r J y).card := by
  by_contra! hn
  linarith only [K.shifted_scores I J x y hv,K.shifted_upper hl hn,
    K.reserve_min hl x I,hc,show 0 < (1/2:ℝ)^D by positivity]

end Kernel

end
end TwoPrimeWindows.Returns
