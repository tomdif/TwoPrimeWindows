module
public import TwoPrimeWindows.FactorLists

/-!
# A bounded number of candidate pairs from one prefix observation

For any maximum b and a reading within eleven of a prefix prediction
there are at most 66 possible pairs of minimum and maximizing step.
The count includes both entries of a tie.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

namespace Price

open scoped Classical

variable {b d i : ℕ} {x : ℝ} {P : Finset Entry}

lemma narrow {S : Finset ℕ} (hs : ∀ i ∈ S, ∀ j ∈ S, j < i+d) : S.card ≤ d := by
  rcases S.eq_empty_or_nonempty with he|he
  · simp [he]
  let a := S.min' he
  have ha (i) (hi : i ∈ S) : a ≤ i := min'_le S _ hi
  rw [← card_range d]
  apply card_le_card_of_injOn (fun i => i-a)
  · intro i hi
    have hh := hs a (min'_mem S he) i hi
    have := ha i hi
    exact mem_range.mpr (show i-a < d by omega)
  intro i hi j hj he'
  change i-a = j-a at he'
  have hi' := ha i hi
  have hj' := ha j hj
  omega

lemma wide {S : Finset ℕ} (he : d < S.card) :
    ∃ i ∈ S, ∃ j ∈ S, i+d ≤ j := by
  by_contra! hh
  exact he.not_ge (narrow hh)

def withTwo (b : ℕ) (x : ℝ) :=
  (range (b+1)).filter (fun k => 10 ≤ k ∧ Fits b 11 x (2,k))

def alongDiagonal (b : ℕ) (x : ℝ) :=
  (range (b+1)).filter (fun m => 5 ≤ m ∧ Fits b 11 x (m,m))

def exceptions (b : ℕ) (x : ℝ) :=
  smallEntries.filter (fun p => Fits b 11 x p)

lemma two_mem : i ∈ withTwo b x ↔ i ≤ b ∧ 10 ≤ i ∧ Fits b 11 x (2,i) := by
  simp [withTwo]

lemma diag_mem : i ∈ alongDiagonal b x ↔ i ≤ b ∧ 5 ≤ i ∧ Fits b 11 x (i,i) := by
  simp [alongDiagonal]

lemma two_count (b : ℕ) (x : ℝ) : (withTwo b x).card ≤ 33 := by
  apply narrow
  intro i hi j hj
  obtain ⟨_,hi,hx⟩ := two_mem.mp hi
  obtain ⟨hj,_,hy⟩ := two_mem.mp hj
  exact double_length hi hj hx hy

lemma diag_count (b : ℕ) (x : ℝ) : (alongDiagonal b x).card ≤ 66 := by
  apply narrow
  intro i hi j hj
  obtain ⟨_,hi,hx⟩ := diag_mem.mp hi
  obtain ⟨hj,_,hy⟩ := diag_mem.mp hj
  exact diag_length hi hj hx hy

lemma exceptions_count (b : ℕ) (x : ℝ) : (exceptions b x).card ≤ 16 :=
  (card_le_card (filter_subset ..)).trans small_count.le

lemma mixed_count (b : ℕ) (x : ℝ) :
    (withTwo b x).card + (alongDiagonal b x).card ≤ 66 := by
  rcases le_or_gt (alongDiagonal b x).card 33 with h|h
  · exact Nat.add_le_add (two_count b x) h
  rcases (withTwo b x).eq_empty_or_nonempty with he|⟨k,hk⟩
  · simpa [he] using diag_count b x
  obtain ⟨i,hi,j,hj,hd⟩ := wide h
  obtain ⟨_,hi,hx⟩ := diag_mem.mp hi
  obtain ⟨_,_,hy⟩ := diag_mem.mp hj
  have hh (u) (hu : u ∈ withTwo b x) : b ≤ 144 ∧ b < u+19 := by
    obtain ⟨hb,ha,hz⟩ := two_mem.mp hu
    exact shared_window hi hd ha hb hx hy hz
  have ha : (withTwo b x).card ≤ 19 := by
    apply narrow
    intro t ht u hu
    exact (two_mem.mp hu).1.trans_lt (hh _ ht).2
  have hb : (alongDiagonal b x).card ≤ 47 := by
    apply narrow
    intro t ht u hu
    obtain ⟨_,ht,h₀⟩ := diag_mem.mp ht
    obtain ⟨hu,_,h₁⟩ := diag_mem.mp hu
    exact short_length (hh k hk).1 ht hu h₀ h₁
  exact Nat.add_le_add ha hb

lemma all_count (b : ℕ) (x : ℝ) :
    (exceptions b x).card + (withTwo b x).card + (alongDiagonal b x).card ≤ 66 := by
  have hc := exceptions_count b x
  rcases le_or_gt 32 b with hb|hb
  · rcases (exceptions b x).eq_empty_or_nonempty with he|⟨p,hp⟩
    · simpa [he] using mixed_count b x
    obtain ⟨hp,hx⟩ := mem_filter.mp hp
    have hd : (alongDiagonal b x).card ≤ 17 := by
      apply narrow
      intro i hi j hj
      have hl := (diag_mem.mp hi).2.1
      obtain ⟨_,hj,hy⟩ := diag_mem.mp hj
      have := small_shared hb hp hj hx hy
      omega
    have := two_count b x
    omega
  have ha : (withTwo b x).card ≤ 22 := by
    apply narrow
    intro i hi j hj
    have := (two_mem.mp hi).2.1
    have := (two_mem.mp hj).1
    omega
  have hd : (alongDiagonal b x).card ≤ 27 := by
    apply narrow
    intro i hi j hj
    have := (diag_mem.mp hi).2.1
    have := (diag_mem.mp hj).1
    omega
  omega

theorem at_most_66
    (hp : ∀ p ∈ P, Admitted p ∧ p.2 ≤ b ∧ Fits b 11 x p) : P.card ≤ 66 := by
  let C := exceptions b x
  let A := (withTwo b x).image (fun k => (2,k))
  let D := (alongDiagonal b x).image (fun k => (k,k))
  have ht : P ⊆ C ∪ A ∪ D := by
    intro p h
    obtain ⟨ha,hb,hx⟩ := hp p h
    rcases three_parts ha with he|⟨hl,he⟩|⟨hl,he⟩
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨he,hx⟩))
    · have hh : (2,p.2) = p := Prod.ext hl.symm rfl
      refine mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨p.2,?_,hh⟩))
      exact two_mem.mpr ⟨hb,he,hh.symm ▸ hx⟩
    have hh : (p.2,p.2) = p := Prod.ext he.symm rfl
    refine mem_union_right _ (mem_image.mpr ⟨p.2,?_,hh⟩)
    exact diag_mem.mpr ⟨hb,hl,hh.symm ▸ hx⟩
  apply (card_le_card ht).trans
  apply (card_union_le _ _).trans
  apply le_trans _ (all_count b x)
  exact Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
    card_image_le

end Price

end Factor.Scalar

end
end TwoPrimeWindows.Returns
