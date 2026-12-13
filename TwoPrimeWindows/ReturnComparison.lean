module
public import TwoPrimeWindows.ReturnEdges
public import TwoPrimeWindows.ReturnProbability

/-!
# Energy of two modes with the same record

Within the band use the exceptional-energy hypothesis. Outside the
band, the signed approximations and equal carries make the difference
small in every scalar projection on the trimmed input.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

variable {v d H B b L : ℕ} {δ E : ℝ} {x : ℕ → Fin d → ℝ}
    {I C A U V W : Finset ℕ} {S : Spectrum (Frequency d)}
    {k l : Frequency d}

structure Precision (d B H v : ℕ) (δ : ℝ) : Prop where
  pos : 0 < v
  close : 2*v*(1/2:ℝ)^H + 2*B*d*δ ≤ 1/(100*v:ℝ)

lemma Models.box_diff (h : Models S x B) (hk : k ∈ S.modes) (hl : l ∈ S.modes)
    (i : Fin d) : |((k-l) i:ℝ)| ≤ 2*B := by
  rw [Pi.sub_apply,Int.cast_sub,two_mul]
  exact (abs_sub ..).trans (add_le_add (h.box k hk i) (h.box l hl i))

lemma Precision.sum_bound (p : Precision d B H v δ) (hu : U.card ≤ v)
    (h : ∀ j ∈ U, S.signal k j ≤ 16*(1/(100*v:ℝ))^2) :
    S.energy U k ≤ 1/16 := by
  have hv : (1:ℝ) ≤ v := by exact_mod_cast p.pos
  have hp : 0 < (v:ℝ) := by linarith
  apply (sum_le_sum h).trans
  rw [sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right
    (show (U.card:ℝ) ≤ v by exact_mod_cast hu) (by positivity))
  field_simp
  nlinarith

lemma Precision.outside (p : Precision d B H v δ) (h : Models S x B)
    (hk : k ∈ S.modes) (hl : l ∈ S.modes)
    (hc : C.card ≤ v) (hu : U ⊆ C)
    (hm : ∀ a ∈ U, circleDist (dot (k-l) (x a)) ≤ (1/2:ℝ)^H)
    (hs : ∀ j ∈ C, j ∉ W → Approx x δ U j) :
    S.energy (C \ W) (k-l) ≤ 1/16 := by
  apply p.sum_bound ((card_le_card sdiff_subset).trans hc)
  intro j hj
  obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
  have hw := (hs j hj hn).project ((card_le_card hu).trans hc)
    (h.box_diff hk hl) (by positivity) hm
  exact (h.upper ..).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (circleDist_nonneg _) (hw.trans p.close) _) (by norm_num))

lemma Models.inside (h : Models S x B) (hc : C ⊆ I) (k l : Frequency d) :
    S.energy (C ∩ W) (k-l) ≤ 8*(S.energy (I ∩ W) k + S.energy (I ∩ W) l) := by
  apply (S.energy_mono (inter_subset_inter hc subset_rfl) _).trans
  unfold Spectrum.energy
  rw [← sum_add_distrib,mul_sum]
  exact sum_le_sum fun j _ => h.diff k l j

theorem Precision.compare (p : Precision d B H v δ) (h : Models S x B)
    (hc : C.card ≤ v) (hi : C ⊆ I) (hu : U ⊆ C)
    (he : 2 ≤ E) (hk : k ∈ S.misses I W E) (hl : l ∈ S.misses I W E)
    (hm : ∀ a ∈ U, circleDist (dot (k-l) (x a)) ≤ (1/2:ℝ)^H)
    (hs : ∀ j ∈ C, j ∉ W → Approx x δ U j)
    (hy : S.energy I l ≤ S.energy I k) :
    16*S.energy C (k-l) ≤ S.energy I k := by
  obtain ⟨hk,h₁⟩ := S.mem_misses.mp hk
  obtain ⟨hl,h₂⟩ := S.mem_misses.mp hl
  obtain ⟨hk',he'⟩ := S.mem_high.mp hk
  have h₃ := p.outside h hk' (S.mem_high.mp hl).1 hc hu hm hs
  have h₄ := h.inside (W:=W) hi k l
  have heq : S.energy (C \ W) (k-l) + S.energy (C ∩ W) (k-l) = S.energy C (k-l) := by
    unfold Spectrum.energy
    rw [← sum_union (by rw [disjoint_left]; simp; grind : Disjoint (C \ W) (C ∩ W))]
    congr 1
    ext
    simp
    grind
  linarith only [h₁,h₂,h₃,h₄,heq,he,he',hy]

end
end TwoPrimeWindows.Returns
