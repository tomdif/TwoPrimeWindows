module
public import TwoPrimeWindows.WordModes
public import TwoPrimeWindows.WordGalois
public import TwoPrimeWindows.WordCompress

/-!
# A small witness for dependence of integer words

Extract active nonconstant frequencies, compress their sum, and
absorb each unit into its row by cyclotomic conjugacy.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Words

open Finset
open scoped Classical

variable {K : Type*} [Field K] {ι : Type*} {S T : Finset ι} {n : ℕ}
  {F : ι → ℕ → K} {C : ι → ℕ → K} {G : ι → ℕ → ℕ → K}
  {i : ι} {z : K}

/-- Unnormalized intersection count for zero-one words, extended
multilinearly to arbitrary integer words. -/
def total (S : Finset ι) (n : ℕ) (w : ι → ℕ → ℤ) (a : ι → ℕ) : ℤ :=
  ∑ t ∈ range n, ∏ i ∈ S, w i ((t+a i)%n)

def Stable (S : Finset ι) (n : ℕ) (w : ι → ℕ → ℤ) : Prop :=
  ∀ a b, total S n w a = total S n w b

variable [CharZero K] {w : ι → ℕ → ℤ}

theorem lift_iff (K : Type*) [Field K] [CharZero K] :
    Fixed S n (repeatRows n (liftRows K w)) ↔ Stable S n w := by
  have hh (a : ι → ℕ) :
      corr S n (repeatRows n (liftRows K w)) a = (total S n w a : K) := by
    simp only [corr,total,repeatRows,liftRows,Int.cast_sum,Int.cast_prod]
  constructor
  · intro he a b
    exact Int.cast_injective (α:=K) ((hh a).symm.trans ((he a b).trans (hh b)))
  · intro he a b
    rw [hh,hh,he a b]

theorem extract_modes (hn : 0 < n) (hz : IsPrimitiveRoot z n) (hf : ¬ Stable S n w) :
    ∃ T ⊆ S, T.Nonempty ∧ ∃ k : ι → ℕ,
      (∀ i ∈ T, 0 < k i ∧ k i < n ∧ coeff n z (liftRows K w i) (k i) ≠ 0) ∧
      n ∣ ∑ i ∈ T, k i := by
  obtain ⟨k,hk,hs,i,hi,he⟩ := find_modes hn hz (mt (lift_iff K).mp hf)
  let T := S.filter fun i => k i ≠ 0
  have ht : T ⊆ S := filter_subset ..
  have hv : k i ≠ 0 := fun h => he (by rw [h]; exact dvd_zero _)
  refine ⟨T,ht,⟨i,mem_filter.mpr ⟨hi,hv⟩⟩,k,fun j hj =>
    ⟨Nat.pos_of_ne_zero (mem_filter.mp hj).2,hk j (ht hj)⟩,?_⟩
  have hg : (∑ j ∈ T, k j) = ∑ j ∈ S, k j :=
    sum_subset ht fun j hj h' => of_not_not fun hu => h' (mem_filter.mpr ⟨hj,hu⟩)
  rwa [hg]

theorem realize_modes (hn : 0 < n) (hz : IsPrimitiveRoot z n)
    (ht : T.Nonempty) (k : ι → ℕ)
    (hk : ∀ i ∈ T, 0 < k i ∧ k i < n ∧ coeff n z (liftRows K w i) (k i) ≠ 0)
    (hs : Relation T k n) : ¬ Stable T n w := by
  obtain ⟨c,hc,hd⟩ := hs
  obtain ⟨i,hi⟩ := ht
  rw [← lift_iff K]
  apply use_modes hn hz (fun j => k j * c j) _ hd
  · refine ⟨i,hi,fun he => ?_⟩
    exact (hk i hi).2.1.not_ge (Nat.le_of_dvd (hk i hi).1
      ((hc i hi).symm.dvd_of_dvd_mul_right he))
  · intro j hj
    exact unit_active hn hz (w j) (k j) (hk j hj).2.2 (hc j hj)

theorem small_of_root (hn : 2 ≤ n) (hz : IsPrimitiveRoot z n) (hf : ¬ Stable S n w) :
    ∃ T ⊆ S, T.Nonempty ∧ T.card ≤ 2*n.primeFactors.card ∧ ¬ Stable T n w := by
  have hp : 0 < n := by omega
  obtain ⟨U,hu,hh,k,hk,hs⟩ := extract_modes hp hz hf
  obtain ⟨T,ht,he,hc,hr⟩ := compress hn hh (fun i hi => (hk i hi).1.ne') hs
  exact ⟨T,ht.trans hu,he,hc,realize_modes hp hz he k (fun i hi => hk i (ht hi)) hr⟩

end LocalTransfer.Dyadic.Profile.Words
