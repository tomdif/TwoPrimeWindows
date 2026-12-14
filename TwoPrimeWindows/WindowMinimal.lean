module
public import TwoPrimeWindows.WindowPrime
public import Mathlib.Tactic.Choose

/-!
# The first dependent subfamily

A minimal obstruction has exactly one outgoing edge from each
vertex. If it has at least three vertices, each edge uses a distinct
prime from the reduced width denominators.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Windows

open Finset
open scoped Classical

variable {ι : Type*} {S T : Finset ι} {q d : ι → ℕ} {P : ℕ} {i j : ι}

structure Minimal (S : Finset ι) (q d : ι → ℕ) : Prop where
  fails : ¬ Acyclic S q d
  smaller : ∀ T ⊂ S, Acyclic T q d

lemma extract (hf : ¬ Acyclic S q d) : ∃ T ⊆ S, Minimal T q d := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he : ∃ T ⊂ S, ¬ Acyclic T q d
    · obtain ⟨T,ht,hn⟩ := he
      obtain ⟨U,hu,h⟩ := ih T ht hn
      exact ⟨U,hu.trans ht.1,h⟩
    · exact ⟨S,Subset.refl _,hf,fun T ht => of_not_not fun hn => he ⟨T,ht,hn⟩⟩

lemma Minimal.outgoing (hm : Minimal S q d) (hi : i ∈ S) :
    ∃ j ∈ S, Edge q d i j := by
  by_contra he
  apply hm.fails
  intro T ht hn
  rcases eq_or_ne T S with rfl|hne
  · exact ⟨i,hi,fun j hj h => he ⟨j,hj,h⟩⟩
  · exact hm.smaller T ⟨ht,fun hs => hne (Subset.antisymm ht hs)⟩ T (Subset.refl _) hn

lemma Minimal.source (hm : Minimal S q d) (hi : i ∈ S) :
    ∃ j ∈ S, Edge q d j i ∧ ∀ k ∈ S, Edge q d j k → k = i := by
  obtain ⟨u,hu,he⟩ := hm.outgoing hi
  have ht : (S.erase i).Nonempty := ⟨u,mem_erase.mpr ⟨he.1.symm,hu⟩⟩
  obtain ⟨j,hj,hs⟩ := hm.smaller _ (erase_ssubset hi) _ (Subset.refl _) ht
  have hj' := mem_of_mem_erase hj
  have hh (k : ι) (hk : k ∈ S) (h : Edge q d j k) : k = i :=
    of_not_not fun hn => hs k (mem_erase.mpr ⟨hn,hk⟩) h
  obtain ⟨k,hk,h⟩ := hm.outgoing hj'
  exact ⟨j,hj',hh k hk h ▸ h,hh⟩

/-- Deleting a vertex leaves a sink whose only outgoing edge led to
the deleted vertex. Those sources exhaust the vertex set. -/
theorem Minimal.unique (hm : Minimal S q d) (hi : i ∈ S)
    {k : ι} (hj : j ∈ S) (hk : k ∈ S) (he : Edge q d i j) (hf : Edge q d i k) : j = k := by
  let _ : Nonempty ι := ⟨i⟩
  have hx (u : ι) (hu : u ∈ S) := hm.source hu
  choose! f hf₁ hf₂ hf₃ using hx
  have hn : Set.InjOn f ↑S := by
    intro u hu v hv huv
    have hh := hf₂ u hu
    rw [huv] at hh
    exact hf₃ v hv u hu hh
  have hs : S.image f = S := by
    refine eq_of_subset_of_card_le ?_ (card_image_of_injOn hn).ge
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    exact hf₁ v hv
  obtain ⟨v,hv,heq⟩ := mem_image.mp (hs.symm ▸ hi : i ∈ S.image f)
  rw [← heq] at he hf
  exact (hf₃ v hv j hj he).trans (hf₃ v hv k hk hf).symm

theorem Minimal.no_pair (hm : Minimal S q d) (hc : 2 < S.card) : NoPair S q d := by
  intro i hi j hj he hf
  have ht : ({i,j} : Finset ι) ⊂ S := by
    refine ⟨two_subset hi hj,fun h => ?_⟩
    exact hc.not_ge ((card_le_card h).trans (card_pair he.1).le)
  obtain ⟨k,hk,hs⟩ := hm.smaller _ ht _ (Subset.refl _) ⟨i,mem_insert_self ..⟩
  rcases mem_insert.mp hk with rfl|hk
  · exact hs _ (mem_insert_of_mem (mem_singleton_self _)) he
  · rw [mem_singleton.mp hk] at hs
    exact hs _ (mem_insert_self ..) hf

/-- A witness at i excludes every other source in the obstruction
from using the same prime. -/
private lemma separate (hm : Minimal S q d) (hc : 2 < S.card) (h : Valid S q d P)
    {p : ℕ} {v : ι} (hi : i ∈ S) (hj : j ∈ S) (hv : v ∈ S)
    (hne : i ≠ j) (he : Edge q d j v)
    (ha : (d i).factorization p < (q i).factorization p)
    (hb : (d i).factorization p ≤ (d j).factorization p)
    (hg : (d j).factorization p < (q j).factorization p)
    (hu : (d j).factorization p < (q v).factorization p) : False := by
  have hf : Edge q d i j := by
    by_contra hn
    exact (hb.trans_lt hg).not_ge (h.le_of_no_edge hi hj hne hn p ha)
  have hne' : i ≠ v := by
    rintro rfl
    exact hm.no_pair hc i hi j hj hf he
  have hr : Edge q d i v := by
    by_contra hn
    exact (hb.trans_lt hu).not_ge (h.le_of_no_edge hi hv hne' hn p ha)
  exact he.1 (hm.unique hi hj hv hf hr)

/-- The size of a minimal obstruction cannot exceed the number of
distinct denominator primes, except for the two-vertex case. -/
theorem Minimal.bound (hm : Minimal S q d) (h : Valid S q d P) (hc : 2 < S.card) :
    S.card ≤ (support S q d).card := by
  have hx (u : ι) (hu : u ∈ S) :
      ∃ p : ℕ, p.Prime ∧ p ∣ denom q d u ∧
        (∃ v ∈ S, Edge q d u v ∧ (d u).factorization p < (q v).factorization p) := by
    obtain ⟨v,hv,he⟩ := hm.outgoing hu
    obtain ⟨p,hp,hf,ht⟩ := h.witness hu hv he
    exact ⟨p,hp,hf,v,hv,he,ht⟩
  choose! f h₁ h₂ h₃ using hx
  apply card_le_card_of_injOn f
  · intro i hi
    exact mem_biUnion.mpr ⟨i,hi,Nat.mem_primeFactors.mpr
      ⟨h₁ i hi,h₂ i hi,(h.denom_pos hi).ne'⟩⟩
  · intro i hi j hj hf
    by_contra hne
    obtain ⟨u,hu,he,ht⟩ := h₃ i hi
    obtain ⟨v,hv,hg,hw⟩ := h₃ j hj
    have ha := (h.prime hi (h₁ i hi)).mp (h₂ i hi)
    have hb := (h.prime hj (h₁ j hj)).mp (h₂ j hj)
    rw [hf] at ht ha
    rcases le_total ((d i).factorization (f j)) ((d j).factorization (f j)) with hl|hl
    · exact separate hm hc h hi hj hv hne hg ha hl hb hw
    · exact separate hm hc h hj hi hu (Ne.symm hne) he hb hl ha ht

theorem support_mono (ht : T ⊆ S) : support T q d ⊆ support S q d := by
  intro p hp
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp hp
  exact mem_biUnion.mpr ⟨i,ht hi,he⟩

/-- A failure is witnessed by a family of at most max(2,r) windows
and two adjacent phase choices, where r counts denominator primes. -/
theorem small_test (h : Valid S q d P) :
    Flat S q d P ↔ ∀ T ⊆ S, T.card ≤ max 2 (support S q d).card → Binary T q d P := by
  refine ⟨fun hf T ht _ => (hf.sub h ht).binary,fun he => ?_⟩
  rw [flat_iff_acyclic h]
  by_contra hn
  obtain ⟨T,ht,hm⟩ := extract hn
  apply hm.fails
  have hc : T.card ≤ max 2 (support S q d).card := by
    rcases le_or_gt T.card 2 with hl|hl
    · exact le_max_of_le_left hl
    · exact le_max_of_le_right ((hm.bound (h.sub ht) hl).trans
        (card_le_card (support_mono ht)))
  exact (he T ht hc).acyclic (h.sub ht)

end LocalTransfer.Dyadic.Profile.Windows
