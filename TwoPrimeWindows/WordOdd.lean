module
public import TwoPrimeWindows.WordExtend

/-!
# The sharper selection bound for odd moduli

There are two places per repeated prime and one per simple prime
once we have a nonempty seed. A squarefree modulus can require a
seed of its own for arbitrary, unweighted frequencies.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Words

open Finset
open scoped Classical

variable {ι : Type*} {S T U : Finset ι} {a b : ι → ℕ} {i j : ι} {m n p e : ℕ}

theorem odd_compress (hn : 2 ≤ n) (ho : ¬ 2 ∣ n)
    (ht : S.Nonempty) (ha : ∀ i ∈ S, a i ≠ 0) (hs : n ∣ ∑ i ∈ S, a i) :
    ∃ T ⊆ S, T.Nonempty ∧ T.card ≤ n.primeFactors.card + max 1 (heavy n).card ∧
      Relation T a n := by
  have hn' : n ≠ 0 := by omega
  have he (p : ℕ) (hp : p ∈ n.primeFactors) : p ≠ 2 := by
    rintro rfl
    exact ho (Nat.mem_primeFactors.mp hp).2.1
  have hd : heavy n ⊆ n.primeFactors := filter_subset ..
  have ht' : heavy n ⊆ n.primeFactors.erase 2 :=
    fun p hp => mem_erase.mpr ⟨he p (hd hp),hd hp⟩
  obtain ⟨V,hv,hb,hc,hu⟩ := select_odd ht ha hn' hs ht'
  have aux : ∃ A, V ⊆ A ∧ A ⊆ S ∧ A.Nonempty ∧
      A.card ≤ (heavy n).card + max 1 (heavy n).card := by
    rcases (heavy n).eq_empty_or_nonempty with h|h
    · rw [h,card_empty] at hc
      have hv' : V = ∅ := card_eq_zero.mp (by omega)
      obtain ⟨i,hi⟩ := ht
      exact ⟨{i},by simp [hv'],singleton_subset_iff.mpr hi,singleton_nonempty _,by simp [h]⟩
    · exact ⟨V,Subset.refl _,hv,hb h,by omega⟩
  obtain ⟨A,hv',hg,hg',hk⟩ := aux
  have hx (p : ℕ) (hp : p ∈ single n) : p.Prime ∧ p ≠ 2 ∧ p ∣ n := by
    have hh := (mem_sdiff.mp hp).1
    obtain ⟨h₁,h₂,_⟩ := Nat.mem_primeFactors.mp hh
    exact ⟨h₁,he p hh,h₂⟩
  obtain ⟨T,ha',hs',hc',hm⟩ := add_units hx hs hg
  refine ⟨T,hs',hg'.mono ha',?_,Relation.local_global hn' (fun p hp => ?_)⟩
  · have hh : (single n).card + (heavy n).card = n.primeFactors.card :=
      card_sdiff_add_card_eq_card hd
    omega
  · by_cases hh : p ∈ heavy n
    · exact hu T (hv'.trans ha') hs' p hh
    · have he' : n.factorization p < 2 :=
        lt_of_not_ge fun he' => hh (mem_filter.mpr ⟨hp,he'⟩)
      have hh' := hm p (mem_sdiff.mpr ⟨hp,hh⟩)
      by_cases heq : n.factorization p = 0
      · exact .plain (by simp [heq])
      · rwa [show n.factorization p = 1 by omega,pow_one]

end LocalTransfer.Dyadic.Profile.Words
