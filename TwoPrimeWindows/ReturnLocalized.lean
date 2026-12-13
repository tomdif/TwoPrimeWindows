module
public import TwoPrimeWindows.ReturnCapture
public import TwoPrimeWindows.ReturnSelection
public import Mathlib.Data.Finset.Sum

/-!
# Comparing frequencies on a bounded set of positions

Small energy gives a carry record on the captured positions.
When a mode has enough energy to pay for all its coordinates,
we simply record it in full.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset Real
noncomputable section

variable {d b B v H L Y t q K : ℕ} {δ E a M : ℝ} {x : ℕ → Fin d → ℝ}
    {I V W C U A N : Finset ℕ} {S : Spectrum (Frequency d)}
    {k l : Frequency d}

/-- Removing a single position can lower energy by at most one. -/
lemma Spectrum.energy_erase (S : Spectrum (Frequency d)) (k : Frequency d)
    (hi : I ⊆ V) :
    S.energy V k ≤ S.energy I k + (V \ I).card := by
  have he : S.energy (V \ I) k + S.energy I k = S.energy V k := sum_sdiff hi
  have hu : S.energy (V \ I) k ≤ ((V \ I).card:ℝ) := by
    apply (sum_le_sum (fun j _ => (S.range k j).2)).trans
    simp
  linarith only [he,hu]

lemma Captured.entries (c : Captured S x b Y V W)
    (o : Orbit x b) (hk : k ∈ S.modes) (he : S.energy V k ≤ Y) (hu : U ⊆ V) :
    o.entries U k ⊆ letters W b := by
  rintro ⟨j,z⟩ hj
  obtain ⟨hjU,hn,rfl⟩ := o.mem_entries.mp hj
  exact mem_letters (by_contra fun h => (c.small k hk he j (mem_sdiff.mpr ⟨hu hjU,h⟩)).not_ge
    (o.jump hn)) (o.carry_bound ..)

lemma Captured.diff (c : Captured S x b Y V W) (m : Models S x B)
    (hc : C ⊆ V) (hk : k ∈ S.modes) (hl : l ∈ S.modes)
    (he : S.energy V k ≤ Y) (hf : S.energy V l ≤ Y) :
    S.energy (C \ W) (k-l) ≤ 1/16 := by
  have hsub : C \ W ⊆ V \ W := sdiff_subset_sdiff hc subset_rfl
  apply (S.energy_mono hsub (k-l)).trans
  apply le_trans (b:=8*(S.energy (V \ W) k + S.energy (V \ W) l))
  · unfold Spectrum.energy
    rw [← sum_add_distrib,mul_sum]
    exact sum_le_sum fun j _ => m.diff k l j
  linarith only [c.tail k hk he,c.tail l hl hf]

lemma energy_split (S : Spectrum (Frequency d)) (k : Frequency d) (C W : Finset ℕ) :
    S.energy (C \ W) k + S.energy (C ∩ W) k = S.energy C k := by
  have hh : C \ W = C \ (C ∩ W) := by ext; simp
  rw [hh]
  exact sum_sdiff inter_subset_left

theorem Captured.compare (c : Captured S x b Y V W) (p : Precision d B H v δ)
    (h : Models S x B) (hw : W.card ≤ v) (hi : I ⊆ V) (hc : C ⊆ I) (hu : U ⊆ C ∩ W)
    (he : 4 ≤ E) (hk : k ∈ S.misses I N E) (hl : l ∈ S.misses I N E)
    (hkV : S.energy V k ≤ Y) (hlV : S.energy V l ≤ Y)
    (hm : ∀ j ∈ U, circleDist (dot (k-l) (x j)) ≤ (1/2:ℝ)^H)
    (hs : ∀ j ∈ C ∩ W, j ∉ N → Approx x δ U j)
    (hy : S.energy I l ≤ S.energy I k) :
    16*S.energy C (k-l) ≤ S.energy I k := by
  obtain ⟨hk,h₁⟩ := S.mem_misses.mp hk
  obtain ⟨hl,h₂⟩ := S.mem_misses.mp hl
  obtain ⟨hk',he'⟩ := S.mem_high.mp hk
  have hl' := (S.mem_high.mp hl).1
  have hw' : (C ∩ W).card ≤ v := (card_le_card inter_subset_right).trans hw
  have h₃ := p.outside h hk' hl' hw' hu hm hs
  have h₄ := h.inside (W:=N) (show C ∩ W ⊆ I from inter_subset_left.trans hc) k l
  have h₅ := c.diff h (hc.trans hi) hk' hl' hkV hlV
  linarith only [h₁,h₂,h₃,h₄,h₅,energy_split S (k-l) C W,
    energy_split S (k-l) (C ∩ W) N,he,he',hy]

def coords (k : Frequency d) : Finset (ℕ × ℤ) :=
  univ.image fun i : Fin d => ((i:ℕ),k i)

lemma coords_size (k : Frequency d) : (coords k).card ≤ d :=
  card_image_le.trans (by simp)

lemma coords_sub (h : Models S x B) (hk : k ∈ S.modes) :
    coords k ⊆ letters (range d) B := by
  intro u hu
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  exact mem_letters (mem_range.mpr i.isLt) (by exact_mod_cast h.box k hk i)

lemma coords_mem (k : Frequency d) (i : Fin d) : ((i:ℕ),k i) ∈ coords k :=
  mem_image.mpr ⟨i,mem_univ _,rfl⟩

lemma coords_unique (h : coords k = coords l) : k = l := by
  funext i
  have hu := coords_mem k i
  rw [h] at hu
  obtain ⟨j,_,hh⟩ := mem_image.mp hu
  have hi : j = i := Fin.ext (congrArg Prod.fst hh)
  subst j
  exact (congrArg Prod.snd hh).symm

lemma Models.zero (h : Models S x B) (C : Finset ℕ) :
    S.energy C 0 ≤ 0 := by
  apply sum_nonpos
  intro j _
  simpa using h.upper 0 j

def alphabet (W : Finset ℕ) (d b B : ℕ) :=
  (letters W b).disjSum (letters (range d) B)

lemma alphabet_bound (hw : W.card + d*(2*B+1) ≤ v) :
    (alphabet W d b B).card ≤ v*(2*b+1) := by
  rw [alphabet,card_disjSum]
  apply (Nat.add_le_add (letters_size W b) (letters_size (range d) B)).trans
  rw [card_range]
  apply le_trans _ (Nat.mul_le_mul_right _ hw)
  rw [add_mul]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _

/-- A record of d coordinate values is permitted once the energy
pays for d letters. This branch uses no positions in the orbit. -/
theorem Captured.labels (c : Captured S x b Y V W)
    (o : Orbit x b) (h : Models S x B) (hw : W.card + d*(2*B+1) ≤ v)
    (hi : I ⊆ V) (hy : 8*a*d+(V \ I).card ≤ (Y:ℝ))
    (p : Precision d B H v δ) (hl : 0 < L) (hn : 0 ≤ a)
    (hlen : 8*a*(b:ℝ)^2 ≤ L) (he : 4 ≤ E)
    (ha : Adequate (Approx x δ) H L A (trim H I ∩ W)) :
    ∃ F : Frequency d → ℕ × Finset ((ℕ × ℤ) ⊕ (ℕ × ℤ)),
      (∀ k ∈ S.misses I (band H A) E, F k ∈ records L (alphabet W d b B)) ∧
      (∀ k ∈ S.misses I (band H A) E, 8*a*(F k).2.card ≤ S.energy I k) ∧
      (∀ k ∈ S.misses I (band H A) E, ∀ l ∈ S.misses I (band H A) E, F k=F l →
        S.energy I l ≤ S.energy I k → 16*S.energy (trim H I) (k-l) ≤ S.energy I k) := by
  obtain ⟨f,hf,hd,hcover⟩ := ha
  have hsub (j : ℕ) (hj : j < L) : f j ⊆ trim H I ∩ W := (hf j hj).trans inter_subset_right
  have hft (j : ℕ) (hj : j < L) : f j ⊆ A ∩ trim H I :=
    (hf j hj).trans (inter_subset_inter subset_rfl inter_subset_left)
  choose i hil hmin using low_layer S hl hft hd
  have hcap (k : Frequency d) (hk : ¬ 8*a*d ≤ S.energy I k) : S.energy V k ≤ Y :=
    (S.energy_erase k hi).trans ((add_le_add_left (le_of_not_ge hk) _).trans hy)
  let U := fun k => edges H (f (i k))
  let F : Frequency d → ℕ × Finset ((ℕ × ℤ) ⊕ (ℕ × ℤ)) := fun k =>
    if 8*a*d ≤ S.energy I k then (0, (∅ : Finset (ℕ × ℤ)).disjSum (coords k))
    else (i k, (o.entries (U k) k).disjSum ∅)
  refine ⟨F,?_,?_,?_⟩
  · intro k hk
    have hk' := (S.mem_high.mp (S.mem_misses.mp hk).1).1
    unfold F
    split
    · exact mem_product.mpr ⟨mem_range.mpr hl,mem_powerset.mpr
        (disjSum_mono (empty_subset _) (coords_sub h hk'))⟩
    next hn' =>
      have hu : U k ⊆ I := edges_sub ((hsub _ (hil k)).trans inter_subset_left)
      exact mem_product.mpr ⟨mem_range.mpr (hil k),mem_powerset.mpr
        (disjSum_mono (c.entries o hk' (hcap k hn') (hu.trans hi)) (empty_subset _))⟩
  · intro k _
    unfold F
    split
    next hh =>
      simp only [card_disjSum,card_empty,zero_add]
      exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast coords_size k)
        (show 0 ≤ 8*a by positivity)) hh
    simp only [card_disjSum,card_empty,add_zero]
    calc
      _ ≤ 8*a*((b:ℝ)^2 * S.energy (U k) k) :=
        mul_le_mul_of_nonneg_left (o.entries_energy h (U k) k) (by positivity)
      _ = 8*a*(b:ℝ)^2 * S.energy (U k) k := by ring
      _ ≤ L*S.energy (U k) k := mul_le_mul_of_nonneg_right hlen (S.energy_nonneg ..)
      _ ≤ _ := hmin k
  · intro k hk l hl heq hy'
    by_cases ek : 8*a*d ≤ S.energy I k
    · have hkl : k = l := by
        by_cases el : 8*a*d ≤ S.energy I l
        · simp only [F,ite_eq_left ek,ite_eq_left el,Prod.mk.injEq,disjSum_inj] at heq
          exact coords_unique heq.2.2
        simp only [F,ite_eq_left ek,ite_eq_right el,Prod.mk.injEq,disjSum_inj] at heq
        funext j
        have hj := coords_mem k j
        rw [heq.2.2] at hj
        exact False.elim (notMem_empty _ hj)
      rw [hkl,sub_self]
      exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (h.zero _)).trans
        (S.energy_nonneg ..)
    have el : ¬ 8*a*d ≤ S.energy I l := fun e => ek (e.trans hy')
    simp only [F,ite_eq_right ek,ite_eq_right el,Prod.mk.injEq,disjSum_inj] at heq
    have hc := heq.2.1
    unfold U at hc
    rw [← heq.1] at hc
    exact c.compare p h (Nat.le_of_add_right_le hw) hi (trim_sub ..) (hsub _ (hil k))
      he hk hl (hcap _ ek) (hcap _ el) (fun _ hj => o.common_edges hc hj)
      (fun j hj hn => hcover j hj hn _ (hil k)) hy'

theorem Captured.code (c : Captured S x b Y V W)
    (o : Orbit x b) (h : Models S x B) (hw : W.card + d*(2*B+1) ≤ v)
    (hi : I ⊆ V) (hy : 8*a*d+(V \ I).card ≤ (Y:ℝ))
    (p : Precision d B H v δ) (r : RecordBounds v b L E a) (he : 4 ≤ E)
    (ha : Adequate (Approx x δ) H L A (trim H I ∩ W)) :
    Nonempty (S.Code I (trim H I) (band H A) E (records L (alphabet W d b B))) := by
  obtain ⟨F,hf,hp,hn⟩ := c.labels o h hw hi hy p r.positive r.nonneg r.length he ha
  have hcost : ((alphabet W d b B).card:ℝ)*exp (-a) ≤ 1/2 := by
    apply le_trans _ r.letters
    apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
    exact_mod_cast alphabet_bound hw
  exact Spectrum.code_of_records r.nonneg hcost r.total F hf hp hn

/-- One distribution on I works for every subset of W that covers
the indicated intersection with the trimmed input. -/
theorem Captured.hits (c : Captured S x b Y V W)
    (o : Orbit x b) (h : Models S x B) (hw : W.card + d*(2*B+1) ≤ v)
    (hi : I ⊆ V) (hy : 8*a*d+(V \ I).card ≤ (Y:ℝ))
    (p : Precision d B H v δ) (r : RecordBounds v b L E a) (he : 4 ≤ E)
    (hc : S.Centered) (hm : 0 < M)
    (ht : S.Level I M E t) (ht' : S.Level (trim H I) M E q) (hq : q < 4*t) :
    Hits (band H) I (candidates (Approx x δ) W H K L {trim H I ∩ W}) := by
  apply Spectrum.hits_of_codes (A:=records L (alphabet W d b B))
    (band H) hm (by linarith only [he]) hc ht ht' hq
  intro A hA
  exact c.code o h hw hi hy p r he ((mem_candidates.mp hA).2 _ (mem_singleton_self _))

end
end TwoPrimeWindows.Returns
