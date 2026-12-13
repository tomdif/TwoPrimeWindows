module
public import TwoPrimeWindows.ReturnTrace
public import TwoPrimeWindows.ReturnControl

/-!
# Shared correction positions for a finite family of prefixes

At most one layer starts too close to the right edge. Grouping
layers in pairs therefore leaves one usable layer per pair.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

variable {b d r D H B L v N : ℕ} {δ : ℝ} {x : ℕ → Fin d → ℝ}
    {K : Kernel d} {A I G P W : Finset ℕ}

theorem Adequate.crop {R : Finset ℕ → ℕ → Prop}
    (h : Adequate R H (2*L) A (range N \ G)) (hs : range (N-H) \ G ⊆ trim H I)
    (hg : G ⊆ P) (ha : band H A ⊆ P) :
    ∃ f : ℕ → Finset ℕ, (∀ i < L, f i ⊆ A ∩ trim H (I ∩ P)) ∧
      (∀ i < L, ∀ l < i, ∀ a ∈ f i, ∀ b ∈ f l, a+H < b ∨ b+H < a) ∧
      ∀ j ∈ range N \ P, ∀ i < L, R (f i) j := by
  classical
  obtain ⟨f,hf,hd,hcover⟩ := h
  let t := fun i : ℕ => if ∀ a ∈ f (2*i), a+H < N then 2*i else 2*i+1
  have ht (i : ℕ) : 2*i ≤ t i ∧ t i ≤ 2*i+1 := by unfold t; split <;> omega
  have hu (i : ℕ) (hi : i < L) : t i < 2*L := by have := ht i; omega
  have he (i : ℕ) (hi : i < L) (a : ℕ) (h : a ∈ f (t i)) : a+H < N := by
    have hm := mem_range.mp (mem_sdiff.mp (mem_inter.mp (hf _ (hu i hi) h)).2).1
    unfold t at h
    split at h
    · next h' => exact h' a h
    next h' =>
      push Not at h'
      obtain ⟨c,hc,hc'⟩ := h'
      have hm' := mem_range.mp (mem_sdiff.mp
        (mem_inter.mp (hf (2*i) (by omega) hc)).2).1
      have := hd (2*i+1) (by omega) (2*i) (by omega) a h c hc
      omega
  refine ⟨fun i => f (t i),?_,?_,?_⟩
  · intro i hi a h
    obtain ⟨ha',hh⟩ := mem_inter.mp (hf _ (hu i hi) h)
    have := he i hi a h
    have h' := hs (mem_sdiff.mpr ⟨mem_range.mpr (show a < N-H by omega),(mem_sdiff.mp hh).2⟩)
    exact mem_inter.mpr ⟨ha',mem_trim.mpr fun j hj =>
      mem_inter.mpr ⟨mem_trim.mp h' j hj,ha (mem_band.mpr ⟨a,ha',by omega⟩)⟩⟩
  · intro i hi l hl
    have := ht i
    have := ht l
    exact hd _ (hu i hi) (t l) (by omega)
  · intro j hj i hi
    exact hcover _ (sdiff_subset_sdiff subset_rfl hg hj)
      (fun h => (mem_sdiff.mp hj).2 (ha h)) _ (hu i hi)

lemma prefix_diff (hi : I ⊆ range N) (hc : range N \ G ⊆ I) (hg : G ⊆ P) :
    I \ (I ∩ P) = range N \ P := by
  ext j
  rw [mem_sdiff,mem_inter]
  exact ⟨fun h => mem_sdiff.mpr ⟨hi h.1,fun e => h.2 ⟨h.1,e⟩⟩,
    fun h => ⟨hc (sdiff_subset_sdiff subset_rfl hg h),fun e => (mem_sdiff.mp h).2 e.2⟩⟩

namespace Budget

variable {p : Budget}

lemma prefix_readout {f : ℕ}
    (a : Adequate (Approx x p.δ) p.H (2*layerCount f p.D) A (range N \ G))
    (ht : range (N-p.H) \ G ⊆ trim p.H I)
    (hg : G ⊆ P) (ha : band p.H A ⊆ P)
    (h : p.Valid d f) (o : Orbit x b) (hs : K.Supported p.B)
    (hz : 20*b*(1+P.card) ≤ p.v) {k : Frequency d} (hk : k ∈ K.modes)
    (hh : (b:ℝ)^2 * (K.spectrum x).energy (I ∩ P) k < layerCount f p.D) :
    (b:ℝ)*variation x (range N \ P) k ≤ 1/1000 := by
  obtain ⟨f,hf,hd,hcover⟩ := a.crop ht hg ha
  have hb : 1 ≤ b := le_trans (by decide : 1 ≤ 2) ((o.lo 0).trans (o.hi 0))
  have hbv : b ≤ p.v := (Nat.le_mul_of_pos_left b (by decide : 0 < 20)).trans
    ((Nat.le_mul_of_pos_right _ (by omega)).trans hz)
  have hv : A.card ≤ p.v := by
    have hu := card_le_card (show A ⊆ P from fun _ h' => ha (mem_band_self _ h'))
    have := (Nat.le_mul_of_pos_left (1+P.card) (by positivity : 0 < 20*b)).trans hz
    omega
  have he' : (ends (range N \ P)).card ≤ 1+P.card := by
    apply (ends_remove (show range N \ P ⊆ range N from sdiff_subset)).trans
    apply Nat.add_le_add (ends_range _) (card_le_card _)
    intro j hj
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hj
    exact by_contra fun hn => h₂ (mem_sdiff.mpr ⟨h₁,hn⟩)
  exact o.small_variation h.precision.pos hbv ((Nat.mul_le_mul_left _ he').trans hz)
    (omitted_phase hf hd hcover o (K.models hs x) h.precision hv (Nat.succ_pos _) hk hh)

theorem Stable.certify (s : p.Stable x K G N)
    (a : Adequate (Approx x p.δ) p.H (2*layerCount b p.D) A (range N \ G))
    (hg : G ⊆ P) (ha : band p.H A ⊆ P)
    (h : p.Valid d b) (o : Orbit x b) (hs : K.Supported p.B) (hl : K.Localized p.D r)
    (hz : 20*b*(1+P.card) ≤ p.v) :
    ∃ J ⊆ range N ∩ P, Certificate x K.modes b r p.D J (range N \ P) := by
  obtain ⟨I,hi,hc,ht,hscore⟩ := s
  have heq := prefix_diff hi hc hg
  have hb : 1 ≤ b := le_trans (by decide : 1 ≤ 2) ((o.lo 0).trans (o.hi 0))
  refine ⟨I ∩ P,inter_subset_inter hi subset_rfl,?_⟩
  rw [← heq]
  refine Kernel.control hs hl h.degree hb inter_subset_left hscore ?_
  intro k hk he
  have hh : (b:ℝ)^2 * (K.spectrum x).energy (I ∩ P) k < layerCount b p.D := by
    unfold layerCount
    push_cast
    linarith only [mul_le_mul_of_nonneg_left he.le (sq_nonneg (b:ℝ))]
  rw [heq]
  exact prefix_readout a ht hg ha h o hs hz hk hh

lemma prefix_layers (x : ℕ → Fin d → ℝ) (G : Finset ℕ) (h : p.Valid d b) (N : ℕ) :
    ∃ A : Finset ℕ, A.card ≤ d*p.u*(2*layerCount b p.D) ∧
      ∀ m ≤ N, Adequate (Approx x p.δ) p.H (2*layerCount b p.D) A (range m \ G) := by
  let C := fun m => range m \ G
  let S := (range (N+1)).image C
  have hn : Nested S := by
    intro A ha T ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    rcases le_total i j with hh|hh
    · exact .inl (sdiff_subset_sdiff (range_mono hh) subset_rfl)
    exact .inr (sdiff_subset_sdiff (range_mono hh) subset_rfl)
  have hv : ∀ T ∈ S, T ⊆ range N := by
    intro T ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact sdiff_subset.trans (range_mono (Nat.le_of_lt_succ (mem_range.mp hi)))
  obtain ⟨A,_,hh,hA⟩ := (torusRule x (range N) h.boxes).layers hn hv p.H (2*layerCount b p.D)
  exact ⟨A,hh,fun m hm => hA _ (mem_image.mpr ⟨m,mem_range.mpr (Nat.lt_succ_of_le hm),rfl⟩)⟩

/-- Choose the exceptional set and all layers once for every
prefix of length at most N. The free subset J may depend on m. -/
theorem certify_prefixes (h : p.Valid d b) (c : ∀ m ≤ N, p.Coverage x K m W)
    (o : Orbit x b) (hs : K.Supported p.B) (hl : K.Localized p.D r)
    (hz : 20*b*(1+2*p.correctionCost d b) ≤ p.v) :
    ∃ P : Finset ℕ, P.card ≤ 2*p.correctionCost d b ∧ ∀ m ≤ N,
      ∃ J ⊆ range m ∩ P, Certificate x K.modes b r p.D J (range m \ P) := by
  obtain ⟨G,hg,hst⟩ := stable_prefixes h c o hs hl
  obtain ⟨A,hh,hA⟩ := prefix_layers x G h N
  let P := G ∪ band p.H A
  have hp : P.card ≤ 2*p.correctionCost d b := by
    apply (card_union_le ..).trans
    apply (Nat.add_le_add hg ((band_size ..).trans (Nat.mul_le_mul_left _ hh))).trans
    unfold correctionCost
    exact le_of_eq (by ring)
  refine ⟨P,hp,fun m hm => ?_⟩
  exact (hst m hm).certify (hA m hm) subset_union_left subset_union_right
    h o hs hl ((Nat.mul_le_mul_left _ (Nat.add_le_add_left hp _)).trans hz)

end Budget

end
end TwoPrimeWindows.Returns
