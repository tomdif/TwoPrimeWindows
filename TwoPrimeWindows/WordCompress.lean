module
public import TwoPrimeWindows.WordChoose

/-!
# A small unit-weighted zero sum

After choosing at most two positions for each odd prime factor
of the modulus, use at most two more for the prime two if necessary.
The number of distinct primes enters without multiplicity.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Words

open Finset
open scoped Classical

variable {ι : Type*} {S T U : Finset ι} {a b : ι → ℕ} {i j : ι} {m n p e : ℕ}

lemma select_odd (ht : S.Nonempty) (ha : ∀ i ∈ S, a i ≠ 0)
    (hn : n ≠ 0) (hs : n ∣ ∑ i ∈ S, a i) {D : Finset ℕ}
    (hd : D ⊆ n.primeFactors.erase 2) :
    ∃ T ⊆ S, (D.Nonempty → T.Nonempty) ∧ T.card ≤ 2*D.card ∧
      ∀ U, T ⊆ U → U ⊆ S → ∀ p ∈ D, Relation U a (p^n.factorization p) := by
  induction D using Finset.induction_on with
  | empty => exact ⟨∅,by simp⟩
  | @insert p D hp ih =>
    obtain ⟨V,hv,_,hc,hh⟩ := ih ((subset_insert ..).trans hd)
    obtain ⟨ho,hp'⟩ := mem_erase.mp (hd (mem_insert_self ..))
    have hpr := (Nat.mem_primeFactors.mp hp').1
    have he := ((hpr.pow_dvd_iff_le_factorization hn).mpr le_rfl).trans hs
    obtain ⟨B,hb,hb',hk,hr⟩ := odd_pair hpr ho ht ha he
    refine ⟨B ∪ V,union_subset hb hv,fun _ => hb'.mono subset_union_left,?_,?_⟩
    · rw [card_insert_of_notMem hp]
      exact (card_union_le B V).trans (by omega)
    · intro U hu hu' q hq
      rcases mem_insert.mp hq with rfl|hq
      · exact hr U (subset_union_left.trans hu) hu'
      · exact hh U (subset_union_right.trans hu) hu' _ hq

theorem compress (hn : 2 ≤ n) (ht : S.Nonempty) (ha : ∀ i ∈ S, a i ≠ 0)
    (hs : n ∣ ∑ i ∈ S, a i) :
    ∃ T ⊆ S, T.Nonempty ∧ T.card ≤ 2*n.primeFactors.card ∧ Relation T a n := by
  have hn' : n ≠ 0 := by omega
  obtain ⟨V,hv,he,hc,hu⟩ := select_odd ht ha hn' hs (Subset.refl _)
  by_cases h₂ : 2 ∈ n.primeFactors
  · have hd := ((Nat.prime_two.pow_dvd_iff_le_factorization hn').mpr le_rfl).trans hs
    obtain ⟨T,ht,ht',htn,hte,hr⟩ := at_two ht ha hd hv
    have := card_erase_add_one h₂
    refine ⟨T,ht',htn,by omega,Relation.local_global hn' (fun p hp => ?_)⟩
    by_cases hh : p = 2
    · rwa [hh]
    · exact hu T ht ht' p (mem_erase.mpr ⟨hh,hp⟩)
  · obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    have hh := erase_eq_of_notMem h₂
    rw [hh] at he hc hu
    exact ⟨V,hv,he ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hd,hn'⟩⟩,hc,
      Relation.local_global hn' (hu V (Subset.refl _) hv)⟩

end LocalTransfer.Dyadic.Profile.Words
