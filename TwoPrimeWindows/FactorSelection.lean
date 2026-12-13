module
public import TwoPrimeWindows.FactorControl
public import TwoPrimeWindows.FactorWork
public import TwoPrimeWindows.ReturnPrefixLayers

/-!
# Simultaneous selection for all intermediate points

Apply the prefix layers at the step endpoints. Keeping the immediate
successors as well controls every omitted shift at the starting
points of the steps.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor

variable {d b r N Y : ℕ} {p : Budget} {K : Kernel d} {x : ℕ → Fin d → ℝ}
    {I G P A W : Finset ℕ}

lemma at_length (s : p.Ready (test K x b) G N)
    (a : Adequate (Approx (nextPoint x) p.δ) p.H (2*layerCount (limit b) p.D) A (range N \ G))
    (hg : G ⊆ P) (ha : band p.H A ⊆ P)
    (h : p.Valid d (limit b)) (o : Orbit x b) (hs : K.Supported p.B) (hl : K.Localized p.D r)
    (hz : 20*b*(1+P.card) ≤ p.v) :
    ∃ J ⊆ range N ∩ guard P, Controls x b r p.D J (range N \ guard P) := by
  obtain ⟨I,hi,hc,ht,hscore⟩ := s
  have heq := prefix_diff hi hc hg
  have hb : 1 ≤ b := le_trans (by decide : 1 ≤ 2) ((o.lo 0).trans (o.hi 0))
  refine ⟨I ∩ P,inter_subset_inter hi (guard_sub _),
    control hs hl h.degree hb inter_subset_left heq hscore ?_⟩
  intro k hk he
  apply Budget.prefix_readout a ht hg ha h (nextOrbit o) hs hz hk
  rw [weak,energy,div_lt_iff₀ (scale_pos b)] at he
  unfold layerCount
  push_cast
  rw [limit_sq]
  linarith only [mul_le_mul_of_nonneg_left he.le (sq_nonneg (b:ℝ))]

theorem choose_prefixes (h : p.Valid d (limit b)) (o : Orbit x b) (hs : K.Supported p.B)
    (hl : K.Localized p.D r) (hc : ∀ m ≤ N, p.Work x (test K x b) m W)
    (ht : p.R ≤ p.T*p.H) (hz : 20*b*(1+4*p.correctionCost d (limit b)) ≤ p.v) :
    ∃ P : Finset ℕ, P.card ≤ 8*p.correctionCost d (limit b)+1 ∧ ∀ m ≤ N,
      ∃ J ⊆ range m ∩ P, Controls x b r p.D J (range m \ P) := by
  obtain ⟨G,hg,hst⟩ := Budget.Work.prefixes h hc
  have hg' : G.card ≤ 4*p.bound d := by
    have := test_cap K x b ht
    omega
  obtain ⟨A,hh,hA⟩ := Budget.prefix_layers (nextPoint x) G h N
  let P := G ∪ band p.H A
  have hp : P.card ≤ 4*p.correctionCost d (limit b) := by
    apply (card_union_le ..).trans
    apply (Nat.add_le_add hg' ((band_size ..).trans (Nat.mul_le_mul_left _ hh))).trans
    unfold Budget.correctionCost
    rw [show (2*p.H+1)*(d*p.u*(2*layerCount (limit b) p.D)) =
      2*((2*p.H+1)*(d*p.u*layerCount (limit b) p.D)) by ring]
    omega
  refine ⟨guard P,by have := guard_card P; omega,fun m hm => ?_⟩
  exact at_length (hst m hm) (hA m hm) subset_union_left subset_union_right h o hs hl
    ((Nat.mul_le_mul_left _ (Nat.add_le_add_left hp _)).trans hz)

end Factor

end
end TwoPrimeWindows.Returns
