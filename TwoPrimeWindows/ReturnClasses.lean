module
public import TwoPrimeWindows.ReturnProbability
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Bounding exceptional weight by grouping equal records

A class is compared to a translate of one positive sum. A weight
assigned to the record pays for its entire class, so a single sum over
the records suffices. The representative is chosen at minimum energy.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns.Spectrum

open Finset Real
noncomputable section
variable {κ α : Type*} (S : Spectrum κ) {I C U W : Finset ℕ}
    {t q : ℕ} {E M : ℝ} {k l : κ}

lemma damping_lower (U : Finset ℕ) (k : κ) :
    exp (-S.energy U k) ≤ S.damping U k := by
  unfold energy damping
  rw [← sum_neg_distrib,Real.exp_sum]
  apply prod_le_prod₀ (fun _ _ => exp_nonneg _)
  intro j _
  obtain ⟨hh,hle⟩ := S.range k j
  have hp := S.factor k j
  apply le_of_mul_le_mul_right _ (exp_pos (S.signal k j))
  rw [← exp_add,neg_add_cancel,exp_zero]
  have h₀ := add_one_le_exp (S.signal k j)
  apply le_trans _ (mul_le_mul_of_nonneg_left h₀ hp.1.le)
  nlinarith only [mul_nonneg hh (sub_nonneg.mpr hle)]

lemma damping_upper (U : Finset ℕ) (k : κ) :
    S.damping U k ≤ exp (-S.energy U k/2) := by
  unfold energy damping
  rw [← sum_neg_distrib,sum_div,Real.exp_sum]
  apply prod_le_prod₀ (fun _ _ => (S.factor ..).1.le)
  intro j _
  apply le_trans _ (add_one_le_exp _)
  linarith

variable [Sub κ]

/-- The spectrum is centered at zero for every translated score. -/
def Centered : Prop :=
  ∀ (U : Finset ℕ) (t : ℕ) (l : κ),
    ∑ k ∈ S.modes, S.weight k * S.damping U (k-l)^t ≤ S.score U t

lemma compare_damping (ht : 0 < t) (he : 16*S.energy C (k-l) ≤ S.energy I k) :
    S.damping I k ^ t ≤
      exp (-S.energy I k/4) * S.damping C (k-l) ^ (4*t) := by
  have hp : (1:ℝ) ≤ t := by exact_mod_cast ht
  calc
    _ ≤ exp (-S.energy I k/2)^t :=
      pow_le_pow_left₀ (S.damping_pos ..).le (S.damping_upper I k) t
    _ ≤ exp (-S.energy I k/4) * exp (-S.energy C (k-l))^(4*t) := by
      rw [← exp_nat_mul,← exp_nat_mul,← exp_add]
      apply exp_le_exp.mpr
      push_cast
      linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg t),
        mul_le_mul_of_nonneg_right hp (S.energy_nonneg I k)]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (exp_nonneg _) (S.damping_lower C (k-l)) _) (exp_nonneg _)

/-- A record for each exceptional mode. The last condition only requires
comparison to a class member of no greater energy. -/
structure Code (I C W : Finset ℕ) (E : ℝ) (A : Finset α) where
  label : κ → α
  price : α → ℝ
  positive : ∀ a ∈ A, 0 ≤ price a
  budget : ∑ a ∈ A, price a ≤ 1/12
  maps : ∀ k ∈ S.misses I W E, label k ∈ A
  pays : ∀ k ∈ S.misses I W E, exp (-S.energy I k/4) ≤ price (label k)
  near : ∀ k ∈ S.misses I W E, ∀ l ∈ S.misses I W E, label k = label l →
    S.energy I l ≤ S.energy I k → 16*S.energy C (k-l) ≤ S.energy I k

variable {S} {A : Finset α}

lemma Code.one_class [DecidableEq α] (c : S.Code I C W E A) (hc : S.Centered)
    (ht : 0 < t) (a : α) (ha : a ∈ A) :
    ∑ k ∈ S.misses I W E with c.label k=a, S.mass I t k ≤ c.price a * S.score C (4*t) := by
  let F := (S.misses I W E).filter fun k => c.label k=a
  have hsub : F ⊆ S.modes := by
    intro k hk
    exact (S.mem_high.mp (S.mem_misses.mp (mem_filter.mp hk).1).1).1
  rcases F.eq_empty_or_nonempty with he|hne
  · change (∑ k ∈ F, S.mass I t k) ≤ _
    rw [he,sum_empty]
    exact mul_nonneg (c.positive a ha) (sum_nonneg fun _ hk => S.mass_nonneg _ _ hk)
  obtain ⟨l,hl,hmin⟩ := F.exists_min_image (S.energy I) hne
  obtain ⟨hlm,hle⟩ := mem_filter.mp hl
  have hbound : (∑ k ∈ F, S.weight k * S.damping C (k-l)^(4*t)) ≤ S.score C (4*t) := by
    apply le_trans _ (hc C (4*t) l)
    exact sum_le_sum_of_subset_of_nonneg hsub
      (fun k hk _ => mul_nonneg (S.nonneg k hk) (pow_nonneg (S.damping_pos ..).le _))
  apply le_trans _ (mul_le_mul_of_nonneg_left hbound (c.positive a ha))
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  have h := S.nonneg _ (hsub hk)
  obtain ⟨hkm,hke⟩ := mem_filter.mp hk
  have hnear := c.near k hkm l hlm (hke.trans hle.symm) (hmin k hk)
  have hp := c.pays k hkm
  rw [hke] at hp
  calc
    _ ≤ S.weight k * (exp (-S.energy I k/4)*S.damping C (k-l)^(4*t)) :=
      mul_le_mul_of_nonneg_left (S.compare_damping ht hnear) h
    _ ≤ S.weight k * (c.price a*S.damping C (k-l)^(4*t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp
        (pow_nonneg (S.damping_pos ..).le _)) h
    _ = _ := by ring

theorem Code.exceptional (c : S.Code I C W E A) (hc : S.Centered)
    (ht : 0 < t) (h : Level S C M E q) (hq : q < 4*t) :
    ∑ k ∈ S.misses I W E, S.mass I t k ≤ M/10 := by
  classical
  rw [← sum_fiberwise_of_maps_to c.maps]
  apply (sum_le_sum (c.one_class hc ht)).trans
  rw [← sum_mul]
  have hn : 0 ≤ S.score C (4*t) := sum_nonneg fun _ hk => S.mass_nonneg _ _ hk
  apply (mul_le_mul_of_nonneg_right c.budget hn).trans
  linarith only [h.stops (4*t) hq]

theorem hits_of_codes {β : Type*} {B : Finset β} (N : β → Finset ℕ)
    (hm : 0 < M) (he : 0 ≤ E) (hc : S.Centered) (ht : Level S I M E t)
    (h : Level S C M E q) (hq : q < 4*t)
    (codes : ∀ a ∈ B, Nonempty (S.Code I C (N a) E A)) : Hits N I B := by
  apply hits_of_misses N hm he ht
  intro a ha
  obtain ⟨c⟩ := codes a ha
  exact c.exceptional hc ht.pos h hq

end
end TwoPrimeWindows.Returns.Spectrum
