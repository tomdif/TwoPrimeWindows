module
public import TwoPrimeWindows.WordWitness
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Testing all subfamilies with twice the number of primes

This statement uses integer words and finite sums alone. It specializes
to periodic binary patterns with any arrangement of occupied slots.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Words

open Finset
open scoped Classical

variable {ι : Type*} {S : Finset ι} {n : ℕ} {w : ι → ℕ → ℤ}

theorem small (hn : 2 ≤ n) (hf : ¬ Stable S n w) :
    ∃ T ⊆ S, T.Nonempty ∧ T.card ≤ 2*n.primeFactors.card ∧ ¬ Stable T n w := by
  let K := AlgebraicClosure ℚ
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K n
  exact small_of_root hn hz hf

/-- Control over all small subfamilies suffices for every subfamily. -/
theorem test (hn : 2 ≤ n) :
    (∀ T ⊆ S, Stable T n w) ↔
      (∀ T ⊆ S, T.card ≤ 2*n.primeFactors.card → Stable T n w) := by
  refine ⟨fun h T ht _ => h T ht,fun h T ht => ?_⟩
  by_contra he
  obtain ⟨U,hu,_,hc,hf⟩ := small hn he
  exact hf (h U (hu.trans ht) hc)

/-- The size of any first failure. -/
theorem bound (hn : 2 ≤ n) (hf : ¬ Stable S n w)
    (he : ∀ T ⊂ S, Stable T n w) : S.card ≤ 2*n.primeFactors.card := by
  obtain ⟨T,ht,_,hc,hu⟩ := small hn hf
  have hh : S ⊆ T := of_not_not fun h => hu (he T ⟨ht,h⟩)
  exact (card_le_card hh).trans hc

end LocalTransfer.Dyadic.Profile.Words
