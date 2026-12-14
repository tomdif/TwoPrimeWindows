module
public import TwoPrimeWindows.WordCapacity
public import TwoPrimeWindows.WordOddBound
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# First failures among arbitrary periodic binary words

Combine the general frequency argument with the available
prime-power frequencies of a nonconstant binary word.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Words

open Finset
open scoped Classical

variable {ι : Type*} {S T : Finset ι} {n p : ℕ} {w : ι → ℕ → ℤ} {i j : ι}

def Bits (S : Finset ι) (n : ℕ) (w : ι → ℕ → ℤ) : Prop :=
  ∀ i ∈ S, ∀ a < n, w i a = 0 ∨ w i a = 1

structure First (S : Finset ι) (n : ℕ) (w : ι → ℕ → ℤ) : Prop where
  fails : ¬ Stable S n w
  smaller : ∀ T ⊂ S, Stable T n w

theorem First.pair (h : First S n w) (hc : 2 < S.card)
    (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) : Stable {i,j} n w := by
  apply h.smaller
  constructor
  · intro k hk
    rcases mem_insert.mp hk with rfl|he
    · exact hi
    · rwa [mem_singleton.mp he]
  · exact fun hs => hc.not_ge ((card_le_card hs).trans (card_pair hne).le)

theorem First.mass (h : First S n w) (hn : 0 < n) (hw : Bits S n w)
    (hi : i ∈ S) : ¬ (n:ℤ) ∣ ∑ a ∈ range n, w i a := by
  have hx : ∃ a < n, w i a = 1 := by
    by_contra he
    apply h.fails
    have ha (b : ι → ℕ) : total S n w b = 0 := by
      apply sum_eq_zero
      intro t _
      have ht := Nat.mod_lt (t+b i) hn
      exact prod_eq_zero hi ((hw i hi _ ht).resolve_right (fun h' => he ⟨_,ht,h'⟩))
    exact fun a b => (ha a).trans (ha b).symm
  have hy : ∃ a < n, w i a = 0 := by
    by_contra he
    apply h.fails
    have ha (b : ι → ℕ) : total S n w b = total (S.erase i) n w b := by
      apply sum_congr rfl
      intro t _
      have ht := Nat.mod_lt (t+b i) hn
      have hu := (hw i hi _ ht).resolve_left (fun h' => he ⟨_,ht,h'⟩)
      rw [← mul_prod_erase S _ hi,hu,one_mul]
    intro a b
    rw [ha,ha,h.smaller _ (erase_ssubset hi) a b]
  obtain ⟨a,ha,hx⟩ := hx
  obtain ⟨b,hb,hy⟩ := hy
  have hl : 0 < ∑ a ∈ range n, w i a := by
    refine sum_pos' (fun t ht => ?_) ⟨a,mem_range.mpr ha,by omega⟩
    have := hw i hi t (mem_range.mp ht)
    omega
  have hu : ∑ a ∈ range n, w i a < (n:ℤ) := by
    have hs : ∑ a ∈ range n, w i a < ∑ _ ∈ range n, (1:ℤ) := by
      refine sum_lt_sum (fun t ht => ?_) ⟨b,mem_range.mpr hb,by omega⟩
      have := hw i hi t (mem_range.mp ht)
      omega
    simpa using hs
  intro hd
  exact hu.not_ge (Int.le_of_dvd hl hd)

theorem First.omega (h : First S n w) (hn : 0 < n) (hw : Bits S n w)
    (hc : 2 < S.card) : S.card ≤ bigOmega n := by
  let K := AlgebraicClosure ℚ
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K n
  exact capacity hn hz (fun _ hi => h.mass hn hw hi) (fun _ hi _ hj => h.pair hc hi hj)

theorem few_layers (hl : ∀ p ∈ n.primeFactors, n.factorization p ≤ 2) :
    bigOmega n ≤ n.primeFactors.card + (heavy n).card := by
  calc
    _ ≤ ∑ p ∈ n.primeFactors, (1 + if 2 ≤ n.factorization p then 1 else 0 : ℕ) := by
      apply sum_le_sum
      intro p hp
      have := hl p hp
      split <;> omega
    _ = _ := by rw [sum_add_distrib,sum_boole]; simp [heavy]

/-- The improved upper bound holds at every odd or cube-free period.
The maximum with two covers a prime period. -/
theorem First.refined (h : First S n w) (hn : 2 ≤ n) (hw : Bits S n w)
    (he : ¬ 2 ∣ n ∨ ∀ p ∈ n.primeFactors, n.factorization p ≤ 2) :
    S.card ≤ max 2 (n.primeFactors.card + (heavy n).card) := by
  rcases le_or_gt S.card 2 with hc|hc
  · exact le_max_of_le_left hc
  apply le_max_of_le_right
  by_cases hl : ∀ p ∈ n.primeFactors, n.factorization p ≤ 2
  · exact (h.omega (by omega) hw hc).trans (few_layers hl)
  have hu := bound_odd hn (he.resolve_right hl) h.fails h.smaller
  push Not at hl
  obtain ⟨p,hp,hf⟩ := hl
  have hv : 0 < (heavy n).card :=
    card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,by omega⟩⟩
  omega

end LocalTransfer.Dyadic.Profile.Words
