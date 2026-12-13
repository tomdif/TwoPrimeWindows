module
public import TwoPrimeWindows.FactorSpectrum
public import TwoPrimeWindows.ReturnControl

/-!
# Correction uniformly over all choices of intermediate points

The original Fourier estimate is applied to the actual list of
points. Its score is bounded from above and the mass on the favorable
frequencies is bounded from below before that list is known.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor

variable {d b r N B D : ℕ} {x y : ℕ → Fin d → ℝ}
    {K : Kernel d} {k : Frequency d} {I J U P V : Finset ℕ}

/-- Choose the intermediate points, the shift from the exterior
and the target bits only after the free positions J are fixed. -/
def Controls (x : ℕ → Fin d → ℝ) (b r D : ℕ) (J U : Finset ℕ) :=
  ∀ y, Between x y b → ∀ z : Fin d → ℝ,
    (∀ k, circleDist (dot k z) ≤ b*variation x U k) →
      ∀ C ⊆ J, 2^J.card < 2^D * (matchesAt y r J (z-pointSum y C)).card

/-- Add zero and each immediate successor to the set. Then each
exterior point is the next point of an earlier exterior index. -/
def guard (P : Finset ℕ) := insert 0 (P ∪ P.image (fun i => i+1))

lemma guard_sub (P : Finset ℕ) : P ⊆ guard P := subset_union_left.trans (subset_insert ..)

lemma guard_card (P : Finset ℕ) : (guard P).card ≤ 2*P.card+1 := by
  rw [two_mul]
  exact (card_insert_le ..).trans (Nat.add_le_add_right
    ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _)) _)

lemma guard_variation (x : ℕ → Fin d → ℝ) (N : ℕ) (P : Finset ℕ) (k : Frequency d) :
    variation x (range N \ guard P) k ≤ variation (nextPoint x) (range N \ P) k := by
  have h : range N \ guard P ⊆ (range N \ P).image (fun j => j+1) := by
    intro j hj
    obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
    have := mem_range.mp hj
    cases j with
    | zero => exact (hn (mem_insert_self ..)).elim
    | succ j =>
      exact mem_image.mpr ⟨j,mem_sdiff.mpr ⟨mem_range.mpr (by omega),
        fun he => hn (mem_insert.mpr (.inr (mem_union_right _
          (mem_image.mpr ⟨j,he,rfl⟩))))⟩,rfl⟩
  have hi : Set.InjOn (fun j : ℕ => j+1) ↑(range N \ P) :=
    fun _ _ _ _ h => Nat.add_right_cancel h
  apply (variation_mono h x k).trans
  rw [variation,sum_image hi]
  exact le_rfl

lemma energy_of_small (hs : K.Supported B) (hb : 1 ≤ b)
    (ht : (b:ℝ)*variation (nextPoint x) U k ≤ 1/1000) :
    (weak K x b).energy U k ≤ 1/32 := by
  have he := (K.models hs (nextPoint x)).variation_energy U k
  have hn : 0 ≤ variation (nextPoint x) U k :=
    sum_nonneg fun _ _ => circleDist_nonneg _
  have hu := le_mul_of_one_le_left hn (by exact_mod_cast hb : (1:ℝ) ≤ b)
  rw [weak,energy,div_le_iff₀ (scale_pos b)]
  linarith only [ht,hu,he,scale_le b]

lemma control (hs : K.Supported B) (hl : K.Localized D r)
    (hd : 1 ≤ D) (hb : 1 ≤ b) (hj : J ⊆ I)
    (heq : I \ J = range N \ P)
    (hscore : (weak K x b).score I 1 < 6*reserve K x b I/5)
    (small : ∀ k ∈ K.modes, (weak K x b).energy J k < 2*(D:ℝ) →
      (b:ℝ)*variation (nextPoint x) (range N \ P) k ≤ 1/1000) :
    Controls x b r D J (range N \ guard P) := by
  have he (k : Frequency d) (hk : k ∈ K.modes)
      (hh : (weak K x b).energy J k < 2*(D:ℝ)) :
      (weak K x b).energy (I \ J) k ≤ 1/32 := by
    rw [heq]
    exact energy_of_small hs hb (small k hk hh)
  have hsum := (weak K x b).retain_score hj he
  intro y h z hz C hc
  apply K.shifted_many (I:=J) hl
  · apply (h.score_bound K J).trans
    have hm : reserve K x b I ≤ K.reserve y J := h.reserve_bound hj
    linarith only [hsum,hscore,hm,reserve_min hl x b I,show 0 < (1/2:ℝ)^D by positivity]
  intro k hk A ha
  obtain ⟨hk,hv⟩ := mem_filter.mp hk
  have hh : (weak K x b).energy J k < 2*(D:ℝ) := by
    apply (h.energy_bound K J k).trans_lt
    linarith only [(K.models hs y).variation_energy J k,hv,
      show (1:ℝ) ≤ D by exact_mod_cast hd]
  rw [show z - pointSum y C + pointSum y A = z + (pointSum y A - pointSum y C) by abel,
    dot_add_right]
  exact (circleDist_add ..).trans (add_le_add
    ((hz k).trans ((mul_le_mul_of_nonneg_left (guard_variation ..)
      (Nat.cast_nonneg b)).trans (small k hk hh))) ((phase_difference ha hc).trans hv))

end Factor

end
end TwoPrimeWindows.Returns
