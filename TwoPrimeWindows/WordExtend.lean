module
public import TwoPrimeWindows.WordCompress

/-!
# Odd prime factors appearing only once

Given some selected entries, a prime appearing just once in the
modulus needs at most one more entry. If the current sum cannot be
made zero with unit weights, exactly one entry is a unit at this
prime. Insert a second unit. Later insertions cannot undo this step.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Words

open Finset
open scoped Classical

variable {ι : Type*} {S T U : Finset ι} {a b : ι → ℕ} {i j : ι} {m n p e : ℕ}

/-- The primes of multiplicity at least two. -/
def heavy (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter fun p => 2 ≤ n.factorization p

/-- The remaining prime factors. -/
def single (n : ℕ) : Finset ℕ := n.primeFactors \ heavy n

theorem add_units {D : Finset ℕ} (hd : ∀ p ∈ D, p.Prime ∧ p ≠ 2 ∧ p ∣ n)
    (hs : n ∣ ∑ i ∈ S, a i) (ht : T ⊆ S) :
    ∃ U, T ⊆ U ∧ U ⊆ S ∧ U.card ≤ T.card + D.card ∧ ∀ p ∈ D, Relation U a p := by
  induction D using Finset.strongInductionOn generalizing T with
  | _ D ih =>
    by_cases he : ∀ p ∈ D, Relation T a p
    · exact ⟨T,Subset.refl _,ht,Nat.le_add_right ..,he⟩
    push Not at he
    obtain ⟨p,hp,hr⟩ := he
    obtain ⟨hpr,ho,hp'⟩ := hd p hp
    have hx : ∃ i ∈ T, ¬ p ∣ a i := by
      by_contra hn
      exact hr (.plain (dvd_sum fun i hi => of_not_not fun h => hn ⟨i,hi,h⟩))
    obtain ⟨i,hi,ha⟩ := hx
    have hy : ∃ j ∈ S, i ≠ j ∧ ¬ p ∣ a j := by
      by_contra hn
      have hl : p ∣ ∑ j ∈ S.erase i, a j := by
        apply dvd_sum
        intro j hj
        obtain ⟨hj,hj'⟩ := mem_erase.mp hj
        exact of_not_not fun h => hn ⟨j,hj',hj.symm,h⟩
      have h := hp'.trans hs
      rw [← add_sum_erase S _ (ht hi),← Nat.dvd_add_iff_left hl] at h
      exact ha h
    obtain ⟨j,hj,hij,hb⟩ := hy
    have ht' : insert j T ⊆ S := by
      intro k hk
      rcases mem_insert.mp hk with rfl|h
      · exact hj
      · exact ht h
    obtain ⟨U,hu,hg,hk,hv⟩ := ih _ (erase_ssubset hp)
      (fun r h => hd _ (mem_of_mem_erase h)) ht'
    refine ⟨U,(subset_insert ..).trans hu,hg,?_,?_⟩
    · have := card_erase_add_one hp
      have := card_insert_le j T
      omega
    · intro q hq
      by_cases heq : q = p
      · rw [heq]
        simpa using odd (e:=1) hpr ho (hu (mem_insert_of_mem hi))
          (hu (mem_insert_self ..)) hij ha hb
      · exact hv q (mem_erase.mpr ⟨heq,hq⟩)

end LocalTransfer.Dyadic.Profile.Words
