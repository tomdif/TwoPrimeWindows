module
public import TwoPrimeWindows.WordOdd
public import TwoPrimeWindows.WordBound

/-!
# Small witnesses at odd common periods

The improved bound holds for signed integer words. For squarefree
periods the separate binary bound saves the initial seed.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Words

open Finset
open scoped Classical

variable {ι : Type*} {S : Finset ι} {n : ℕ} {w : ι → ℕ → ℤ}

theorem small_odd (hn : 2 ≤ n) (ho : ¬ 2 ∣ n) (hf : ¬ Stable S n w) :
    ∃ T ⊆ S, T.Nonempty ∧ T.card ≤ n.primeFactors.card + max 1 (heavy n).card ∧
      ¬ Stable T n w := by
  let K := AlgebraicClosure ℚ
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K n
  have hp : 0 < n := by omega
  obtain ⟨U,hu,hh,k,hk,hs⟩ := extract_modes hp hz hf
  obtain ⟨T,ht,he,hc,hr⟩ := odd_compress hn ho hh (fun i hi => (hk i hi).1.ne') hs
  exact ⟨T,ht.trans hu,he,hc,realize_modes hp hz he k (fun i hi => hk i (ht hi)) hr⟩

theorem bound_odd (hn : 2 ≤ n) (ho : ¬ 2 ∣ n) (hf : ¬ Stable S n w)
    (he : ∀ T ⊂ S, Stable T n w) :
    S.card ≤ n.primeFactors.card + max 1 (heavy n).card := by
  obtain ⟨T,ht,_,hc,hu⟩ := small_odd hn ho hf
  exact (card_le_card (show S ⊆ T from of_not_not fun h => hu (he T ⟨ht,h⟩))).trans hc

end LocalTransfer.Dyadic.Profile.Words
