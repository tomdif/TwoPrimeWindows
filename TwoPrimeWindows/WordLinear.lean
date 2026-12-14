module
public import TwoPrimeWindows.RowExpansion

/-!
# Linearity for words of period n

This specializes the finite expansion lemma to the first n times.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Words

open Finset
open scoped Classical

variable {K : Type*} [Field K] {ι : Type*} {S T : Finset ι} {n : ℕ}
  {F : ι → ℕ → K} {C : ι → ℕ → K} {G : ι → ℕ → ℕ → K}
  {i : ι} {z : K}

/-- Joint correlation, with each input given as a function on natural
times. Periodicity is required only in the Fourier specialization. -/
def corr (S : Finset ι) (n : ℕ) (F : ι → ℕ → K) (a : ι → ℕ) : K :=
  ∑ t ∈ range n, ∏ i ∈ S, F i (t + a i)

/-- Constancy under all independent shifts of the rows. -/
def Fixed (S : Finset ι) (n : ℕ) (F : ι → ℕ → K) : Prop :=
  ∀ a b, corr S n F a = corr S n F b

lemma corr_congr {H : ι → ℕ → K} (he : ∀ i ∈ S, F i = H i) (n : ℕ) (a : ι → ℕ) :
    corr S n F a = corr S n H a := by
  exact sum_congr rfl fun t _ => prod_congr rfl fun i hi => by rw [he i hi]

lemma Fixed.congr {H : ι → ℕ → K} (hf : Fixed S n F) (he : ∀ i ∈ S, F i = H i) :
    Fixed S n H := by
  intro a b
  rw [← corr_congr he,← corr_congr he,hf a b]

theorem vary (h : ¬Fixed S n F)
    (he : ∀ i ∈ S, ∃ L : K, L ≠ 0 ∧ ∀ t,
      L * F i t = ∑ k ∈ range n, C i k * G i k t) :
    ∃ k : ι → ℕ, (∀ i ∈ S, k i < n ∧ C i (k i) ≠ 0) ∧
      ¬ Fixed S n (fun i => G i (k i)) := by
  obtain ⟨k,hk,hh⟩ := RowExpansion.vary (D := range n) (U := range n)
    (G := G) (C := C) (F := F) (S := S) h he
  exact ⟨k, fun i hi => ⟨mem_range.mp (hk i hi).1, (hk i hi).2⟩,hh⟩

end LocalTransfer.Dyadic.Profile.Words
