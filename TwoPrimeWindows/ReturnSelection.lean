module
public import TwoPrimeWindows.ReturnComparison
public import TwoPrimeWindows.ReturnRecords

/-!
# Construction of a common distribution from the expanding coordinates

The layer of least edge energy gives a short record for each mode.
The signed approximations and agreement of carries bound the
difference energy. This supplies the hypotheses of the abstract
weight calculation for every adequate candidate set.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset Real
noncomputable section
variable {v d H B b L K t q : ℕ} {δ E a M : ℝ} {x : ℕ → Fin d → ℝ}
    {I C A V : Finset ℕ} {S : Spectrum (Frequency d)}

lemma low_layer (S : Spectrum (Frequency d)) {f : ℕ → Finset ℕ}
    (hL : 0 < L) (hf : ∀ i < L, f i ⊆ A ∩ trim H I)
    (hd : ∀ i < L, ∀ l < i, ∀ a ∈ f i, ∀ b ∈ f l, a+H < b ∨ b+H < a)
    (k : Frequency d) :
    ∃ i < L, (L:ℝ)*S.energy (edges H (f i)) k ≤ S.energy I k := by
  let g := fun i => edges H (f i)
  have hsub : (range L).biUnion g ⊆ I := by
    intro j hj
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp hj
    exact edges_sub ((hf i (mem_range.mp hi)).trans inter_subset_right) he
  have hpair : (↑(range L) : Set ℕ).PairwiseDisjoint g := by
    intro i hi l hl hn
    rcases lt_or_gt_of_ne hn with he|he
    · exact (edges_disjoint (hd l (mem_range.mp hl) i he)).symm
    · exact edges_disjoint (hd i (mem_range.mp hi) l he)
  obtain ⟨i,hi,hm⟩ := (range L).exists_min_image (fun i => S.energy (g i) k)
    ⟨0,mem_range.mpr hL⟩
  refine ⟨i,mem_range.mp hi,?_⟩
  have hw := sum_le_sum hm
  rw [sum_const,card_range,nsmul_eq_mul] at hw
  apply hw.trans
  have hb := S.energy_mono hsub k
  unfold Spectrum.energy at hb
  rw [sum_biUnion hpair] at hb
  exact hb

/-- Conditions on the number of layers and the cost per nonzero carry. -/
structure RecordBounds (v b L : ℕ) (E a : ℝ) : Prop where
  positive : 0 < L
  large : 2 ≤ E
  nonneg : 0 ≤ a
  length : 8*a*(b:ℝ)^2 ≤ L
  letters : (v:ℝ)*(2*b+1)*exp (-a) ≤ 1/2
  total : L*exp (-E/8) ≤ 1/24

theorem adequate_code (o : Orbit x b) (h : Models S x B) (hv : V.card ≤ v)
    (hi : I ⊆ V) (p : Precision d B H v δ) (r : RecordBounds v b L E a)
    (ha : Adequate (Approx x δ) H L A (trim H I)) :
    Nonempty (S.Code I (trim H I) (band H A) E (records L (letters V b))) := by
  obtain ⟨f,hf,hd,hcover⟩ := ha
  choose i hil hmin using low_layer S r.positive hf hd
  let F := fun k => (i k, o.entries (edges H (f (i k))) k)
  have hcost : ((letters V b).card:ℝ)*exp (-a) ≤ 1/2 := by
    apply le_trans _ r.letters
    apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
    exact_mod_cast (letters_size V b).trans (Nat.mul_le_mul_right _ hv)
  refine Spectrum.code_of_records r.nonneg hcost r.total F ?_ ?_ ?_
  · intro k _
    have hu := edges_sub ((hf _ (hil k)).trans inter_subset_right)
    exact mem_product.mpr ⟨mem_range.mpr (hil k),mem_powerset.mpr
      (o.entries_sub (hu.trans hi) k)⟩
  · intro k _
    let J := edges H (f (i k))
    have hn := r.nonneg
    calc
      _ ≤ 8*a*((b:ℝ)^2 * S.energy J k) :=
        mul_le_mul_of_nonneg_left (o.entries_energy h J k) (by positivity)
      _ = 8*a*(b:ℝ)^2 * S.energy J k := by ring
      _ ≤ L*S.energy J k := mul_le_mul_of_nonneg_right r.length (S.energy_nonneg J k)
      _ ≤ _ := hmin k
  · intro k hk l hl he hy
    have he₁ : i k = i l := congrArg Prod.fst he
    have he₂ : o.entries (edges H (f (i k))) k =
        o.entries (edges H (f (i l))) l := congrArg Prod.snd he
    rw [← he₁] at he₂
    have hsub := trim_sub H I
    exact p.compare h ((card_le_card (hsub.trans hi)).trans hv) hsub
      ((hf _ (hil k)).trans inter_subset_right) r.large hk hl
      (fun _ hh => o.common_edges he₂ hh)
      (fun j hj hn => hcover j hj hn _ (hil k)) hy

/-- The same distribution works for all adequate subsets, including
those that are found only after the subsequent deletions. -/
theorem orbit_hits (o : Orbit x b) (h : Models S x B) (hv : V.card ≤ v)
    (hi : I ⊆ V) (p : Precision d B H v δ) (r : RecordBounds v b L E a)
    (hc : S.Centered) (hm : 0 < M)
    (ht : S.Level I M E t) (ht' : S.Level (trim H I) M E q) (hq : q < 4*t) :
    Hits (band H) I (candidates (Approx x δ) V H K L {trim H I}) := by
  apply Spectrum.hits_of_codes (A:=records L (letters V b))
    (band H) hm (by linarith only [r.large]) hc ht ht' hq
  intro A hA
  exact adequate_code o h hv hi p r
    ((mem_candidates.mp hA).2 (trim H I) (mem_singleton_self _))

theorem advance_orbit {S₀ : Finset (Finset ℕ)} {D : Finset ℕ} {n : ℕ}
    (o : Orbit x b) (h : Models S x B) (hv : V.card ≤ v)
    (hi : I ⊆ V) (p : Precision d B H v δ) (r : RecordBounds v b L E a)
    (hc : S.Centered) (hm : 0 < M)
    (ht : S.Level I M E t) (ht' : S.Level (trim H I) M E q) (hq : q < 4*t)
    (hist : History (Approx x δ) V H K L S₀ D n)
    (prev : ∀ T ∈ S₀, trim H I ⊆ T) (hd : Disjoint I D) :
    ∃ j ∈ I, History (Approx x δ) V H K L (insert (trim H I) S₀) (insert j D) (n+1) :=
  hist.advance ((trim_sub ..).trans hi) prev hd (orbit_hits o h hv hi p r hc hm ht ht' hq)

end
end TwoPrimeWindows.Returns
