module
public import TwoPrimeWindows.ArcGap

/-!
# Sharp concentration in a short arc

A restriction on small pair distances improves the fraction that can
be kept from 1/s to K/(sK-1). The restriction can bound either the
number of distinct distances or the largest small distance.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Cost

open Finset
open scoped Classical

namespace Arc

variable {s p x y J K c : ℕ} {E D : Finset ℕ}
    {α : Type*} {A : Finset α} {v : α → ℕ}

def denom (s K : ℕ) := s*(K+1)-1

/-- Allowed directed distances in a closed arc of radius p/s,
with c units of margin after scaling by s. -/
structure Eligible (s K c p : ℕ) (D : Finset ℕ) : Prop where
  margin : ∀ d ∈ D, s*d+c ≤ p
  choice : D.card ≤ K ∨ ∀ d ∈ D, denom s K*d < K*p

def Allowed (s p : ℕ) (E D : Finset ℕ) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, s*dist p x y ≤ p → dist p x y ∈ D

lemma Allowed.limit {C : Finset ℕ} {f : ℕ → ℕ}
    (h : Allowed s p E D) (he : Eligible s K c p D) (hc : Cycle s p E C f) :
    turns C f ≤ K := by
  rcases he.choice with hk|hk
  · apply hc.list_bound
    intro x hx
    let S := E.filter fun y => s*dist p x y ≤ p
    have hf : S.image (dist p x) ⊆ D := by
      apply image_subset_iff.mpr
      exact fun y hy => h x hx y (mem_filter.mp hy).1 (mem_filter.mp hy).2
    have hi : Set.InjOn (dist p x) (↑S) := by
      intro y hy z hz
      exact dist_unique (hc.grid y (mem_filter.mp hy).1)
        (hc.grid z (mem_filter.mp hz).1) (hc.grid x hx)
    have ht := (card_le_card hf).trans hk
    rwa [card_image_of_injOn hi] at ht
  · obtain ⟨x,hx⟩ := hc.nonempty
    have hz := h x (hc.sub hx) x (hc.sub hx) (by simp [dist_self])
    obtain ⟨J,hJ,hmax⟩ := D.exists_max_image id ⟨_,hz⟩
    exact hc.turn_bound (J:=J)
      (fun i hi j hj hh => hmax _ (h i hi j hj hh))
      ((Nat.le_add_right _ c).trans (he.margin _ hJ)) (hk J hJ)

/-- The weights are multiplicities of the map v. This holds for any
finite index set and any integer modulus. -/
theorem concentration (hs : 2 ≤ s) (hp : 0 < p) (hv : ∀ a ∈ A, v a < p)
    (he : Eligible s K c p D) (hall : Allowed s p (A.image v) D) :
    ∃ x < p, ∃ B ⊆ A, K*A.card ≤ (s*K-1)*B.card ∧
      ∀ b ∈ B, dist p x (v b) ∈ D := by
  rcases A.eq_empty_or_nonempty with h|h
  · subst A
    exact ⟨0,hp,∅,Subset.rfl,by simp,by simp⟩
  have hg (x : ℕ) (hx : x ∈ A.image v) : x < p := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact hv a ha
  obtain ⟨C,f,hc⟩ := make hs (h.image v) hg
  obtain ⟨x,hx,hh⟩ := hc.heavy hv (hall.limit he hc)
  refine ⟨x,hc.inside hx,across p x (f x) A v,filter_subset ..,hh,?_⟩
  intro b hb
  obtain ⟨hb,hu⟩ := mem_filter.mp hb
  have ht : v b ∈ A.image v := mem_image_of_mem _ hb
  exact hall x (hc.sub hx) _ ht (hc.small hx ht hu)

end Arc

end LocalTransfer.Dyadic.Profile.Cost
