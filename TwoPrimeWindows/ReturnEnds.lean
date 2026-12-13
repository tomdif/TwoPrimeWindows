module
public import TwoPrimeWindows.ReturnEdges

/-!
# Counting positions by the length of their remaining interval

A run contributes its right endpoint. Instead of keeping the lengths
of all runs, count the positions that still have H successors. Erasing
an initial segment of each run then has a particularly simple cost.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

variable {H j i n : ℕ} {I J : Finset ℕ}

def ends (I : Finset ℕ) := I.filter (fun j => j+1 ∉ I)

@[simp] lemma mem_ends : j ∈ ends I ↔ j ∈ I ∧ j+1 ∉ I := by simp [ends]

lemma ends_range (n : ℕ) : (ends (range n)).card ≤ 1 := by
  rw [card_le_one]
  intro i hi j hj
  simp only [mem_ends,mem_range] at hi hj
  omega

lemma ends_trim_sub : ends (trim H I) ⊆ (ends I).image (fun j => j-H) := by
  intro j hj
  obtain ⟨hj,hn⟩ := mem_ends.mp hj
  refine mem_image.mpr ⟨j+H,mem_ends.mpr ⟨mem_trim.mp hj H le_rfl,?_⟩,
    Nat.add_sub_cancel ..⟩
  intro he
  apply hn
  refine mem_trim.mpr fun i hi => ?_
  by_cases h : i < H
  · rw [show j+1+i=j+(i+1) by omega]
    exact mem_trim.mp hj _ h
  rw [show j+1+i=j+H+1 by omega]
  exact he

lemma ends_trim (H : ℕ) (I : Finset ℕ) : (ends (trim H I)).card ≤ (ends I).card :=
  (card_le_card ends_trim_sub).trans card_image_le

lemma ends_remove (h : J ⊆ I) : (ends J).card ≤ (ends I).card + (I \ J).card := by
  have hs : ends J ⊆ ends I ∪ (I \ J).image (fun i => i-1) := by
    intro j hj
    obtain ⟨hj,hn⟩ := mem_ends.mp hj
    by_cases he : j+1 ∈ I
    · exact mem_union.mpr (.inr (mem_image.mpr
        ⟨j+1,mem_sdiff.mpr ⟨he,hn⟩,Nat.add_sub_cancel ..⟩))
    exact mem_union.mpr (.inl (mem_ends.mpr ⟨h hj,he⟩))
  exact (card_le_card hs).trans ((card_union_le ..).trans
    (Nat.add_le_add_left card_image_le _))

@[simp] lemma trim_zero (I : Finset ℕ) : trim 0 I = I := by ext; simp

lemma trim_succ (H : ℕ) (I : Finset ℕ) :
    trim (H+1) I = trim H I \ ends (trim H I) := by
  ext j
  rw [mem_sdiff,mem_ends]
  constructor
  · intro h
    have h₁ := mem_trim.mp h
    refine ⟨mem_trim.mpr (fun i hi => h₁ i (by omega)),fun hn => hn.2 ?_⟩
    exact mem_trim.mpr fun i hi => by rw [add_assoc]; exact h₁ _ (by omega)
  · rintro ⟨hj,h⟩
    have he : j+1 ∈ trim H I := by by_contra hn; exact h ⟨hj,hn⟩
    refine mem_trim.mpr fun i hi => ?_
    cases i with
    | zero => exact trim_sub _ _ hj
    | succ i =>
      rw [show j+i.succ=j+1+i by omega]
      exact mem_trim.mp he i (by omega)

lemma trim_cost (H : ℕ) (I : Finset ℕ) :
    I.card ≤ (trim H I).card + H * (ends I).card := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [trim_succ,card_sdiff_of_subset (show ends (trim H I) ⊆ trim H I from filter_subset ..),Nat.succ_mul]
    have := ends_trim H I
    omega

lemma trim_strict (hh : 0 < H) (hi : I.Nonempty) : (trim H I).card < I.card := by
  apply card_lt_card
  refine ⟨trim_sub ..,fun h => ?_⟩
  have := I.le_max' _ (mem_trim.mp (h (I.max'_mem hi)) 1 hh)
  omega

lemma trim_remove (H : ℕ) (h : J ⊆ I) :
    (trim H I).card ≤ (trim H J).card + (H+1)*(I \ J).card := by
  let back := fun j : ℕ => (range (H+1)).image (fun i => j-i)
  have hs : trim H I \ trim H J ⊆ (I \ J).biUnion back := by
    intro j hj
    obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
    rw [mem_trim] at hn
    push Not at hn
    obtain ⟨i,hi,hj'⟩ := hn
    exact mem_biUnion.mpr ⟨j+i,mem_sdiff.mpr ⟨mem_trim.mp hj i hi,hj'⟩,
      mem_image.mpr ⟨i,mem_range.mpr (by omega),Nat.add_sub_cancel ..⟩⟩
  have hc : (trim H I \ trim H J).card ≤ (H+1)*(I \ J).card := by
    apply (card_le_card hs).trans
    apply card_biUnion_le.trans
    have hj (j : ℕ) : (back j).card ≤ H+1 := card_image_le.trans (card_range _).le
    simpa only [sum_const,smul_eq_mul,mul_comm] using sum_le_sum (s:=I \ J)
      (fun j _ => hj j)
  rw [card_sdiff_of_subset (trim_mono H h)] at hc
  omega

lemma trim_twice (H : ℕ) (I : Finset ℕ) :
    (trim H I).card ≤ (trim H (trim H I)).card + H * (ends I).card :=
  (trim_cost H (trim H I)).trans (Nat.add_le_add_left (Nat.mul_le_mul_left H (ends_trim ..)) _)

/-- If the predicate persists along each surviving interval, trimming
commutes with its filter. No new right endpoint is created. -/
lemma persistent {P : ℕ → Prop} [DecidablePred P] (H : ℕ)
    (hp : ∀ j ∈ I, j+1 ∈ I → P j → P (j+1)) :
    ends (I.filter P) ⊆ ends I ∧ trim H (I.filter P) = (trim H I).filter P := by
  constructor
  · intro j hj
    obtain ⟨hj,hn⟩ := mem_ends.mp hj
    obtain ⟨hj,hy⟩ := mem_filter.mp hj
    exact mem_ends.mpr ⟨hj,fun h => hn (mem_filter.mpr ⟨h,hp j hj h hy⟩)⟩
  ext j
  rw [mem_filter]
  constructor
  · intro hj
    exact ⟨trim_mono H (filter_subset _ _) hj,(mem_filter.mp (trim_sub H _ hj)).2⟩
  rintro ⟨hj,hp'⟩
  rw [mem_trim] at hj ⊢
  intro i hi
  refine mem_filter.mpr ⟨hj i hi,?_⟩
  induction i with
  | zero => exact hp'
  | succ i ih =>
    exact hp (j+i) (hj _ (by omega)) (hj _ hi) (ih (by omega))

end
end TwoPrimeWindows.Returns
