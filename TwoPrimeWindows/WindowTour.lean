module
public import TwoPrimeWindows.WindowMinimal

/-!
# The cycle formed by a minimal obstruction

The successor and predecessor are given as maps on the index type.
Their values off S play no role.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Windows

open Finset
open scoped Classical

variable {ι : Type*} {S T : Finset ι} {q d s r : ι → ℕ} {P p : ℕ} {i j k : ι} {f g : ι → ι}

/-- A single cycle of length at least three on S. -/
structure Tour (S : Finset ι) (f g : ι → ι) : Prop where
  size : 2 < S.card
  next : ∀ i ∈ S, f i ∈ S
  prev : ∀ i ∈ S, g i ∈ S
  left : ∀ i ∈ S, g (f i) = i
  right : ∀ i ∈ S, f (g i) = i
  move : ∀ i ∈ S, i ≠ f i
  forward : ∀ i ∈ S, f i ≠ g i
  exit : ∀ T ⊂ S, T.Nonempty → ∃ i ∈ T, f i ∉ T

def Follows (S : Finset ι) (q d : ι → ℕ) (f : ι → ι) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, Edge q d i j ↔ f i = j

lemma Tour.ne_prev (ht : Tour S f g) (hi : i ∈ S) : i ≠ g i := by
  intro he
  exact ht.move (g i) (ht.prev i hi) ((ht.right _ hi).trans he).symm

lemma Tour.forward' (ht : Tour S f g) (hi : i ∈ S) : f (f i) ≠ i := by
  exact fun he => ht.forward (f i) (ht.next i hi) (he.trans (ht.left i hi).symm)

lemma Tour.prev' (ht : Tour S f g) (hi : i ∈ S) : g (g i) ≠ i := by
  exact fun he => ht.forward (g i) (ht.prev i hi) ((ht.right i hi).trans he.symm)

lemma Tour.minimal (ht : Tour S f g) (hf : Follows S q d f) : Minimal S q d := by
  constructor
  · intro ha
    obtain ⟨i,hi,hs⟩ := ha S (Subset.refl _) (card_pos.mp (by have := ht.size; omega))
    exact hs _ (ht.next i hi) ((hf i hi _ (ht.next i hi)).mpr rfl)
  · intro T hu U hv hn
    have he : U ⊂ S := ⟨hv.trans hu.1,fun hr => hu.2 (hr.trans hv)⟩
    obtain ⟨i,hi,ho⟩ := ht.exit U he hn
    exact ⟨i,hi,fun j hj h => ho (((hf i (he.1 hi) j (he.1 hj)).mp h).symm ▸ hj)⟩

theorem Minimal.tour (hm : Minimal S q d) (hc : 2 < S.card) :
    ∃ f g, Tour S f g ∧ Follows S q d f := by
  obtain ⟨a,_⟩ := card_pos.mp (show 0 < S.card by omega)
  let _ : Nonempty ι := ⟨a⟩
  have h₁ (i : ι) (hi : i ∈ S) := hm.outgoing hi
  have h₂ (i : ι) (hi : i ∈ S) := hm.source hi
  choose! f hf ef using h₁
  choose! g hg eg _ using h₂
  have hh : Follows S q d f := by
    intro i hi j hj
    exact ⟨hm.unique hi (hf i hi) hj (ef i hi),fun he => he ▸ ef i hi⟩
  have hr (i : ι) (hi : i ∈ S) : f (g i) = i :=
    (hh _ (hg i hi) i hi).mp (eg i hi)
  have hs : S.image f = S := by
    ext i
    refine ⟨fun he => ?_,fun hi => mem_image.mpr ⟨g i,hg i hi,hr i hi⟩⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    exact hf j hj
  have hin : Set.InjOn f ↑S := card_image_iff.mp (by rw [hs])
  refine ⟨f,g,⟨hc,hf,hg,fun i hi => hin (hg _ (hf i hi)) hi (hr _ (hf i hi)),
    hr,fun i hi => (ef i hi).1,?_,?_⟩,hh⟩
  · intro i hi he
    exact hm.no_pair hc i hi _ (hf i hi) (ef i hi) (he.symm ▸ eg i hi)
  · intro T ht hn
    obtain ⟨i,hi,hs⟩ := hm.smaller T ht T (Subset.refl _) hn
    exact ⟨i,hi,fun h => hs _ h (ef i (ht.1 hi))⟩

end LocalTransfer.Dyadic.Profile.Windows
