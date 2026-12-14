module
public import TwoPrimeWindows.WordLayers
public import Mathlib.Data.Finset.Sigma

/-!
# Counting prime-power frequencies

A row whose sum is not a multiple of the period must use a frequency
of prime-power order. Pairwise invariant rows cannot use the same
one. This yields a bound by the number of prime factors counted
with multiplicity.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Words

open Finset
open scoped Classical

variable {K : Type*} [Field K] {ι : Type*} {S T : Finset ι} {n : ℕ}
  {F : ι → ℕ → K} {C : ι → ℕ → K} {G : ι → ℕ → ℕ → K}
  {i : ι} {z : K}

/-- Total number of prime factors, counted with multiplicity. -/
def bigOmega (n : ℕ) := ∑ p ∈ n.primeFactors, n.factorization p

def labels (n : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  n.primeFactors.sigma fun p => range (n.factorization p)

lemma labels_card (n : ℕ) : (labels n).card = bigOmega n := by
  simp only [labels,card_sigma,card_range,bigOmega]

def freq (n : ℕ) (u : Σ _ : ℕ, ℕ) : ℕ := n / u.1 ^ (u.2 + 1)

lemma freq_bounds (hn : 0 < n) {u : Σ _ : ℕ, ℕ} (hu : u ∈ labels n) :
    0 < freq n u ∧ freq n u < n := by
  obtain ⟨hp,hj⟩ := mem_sigma.mp hu
  have h := (Nat.mem_primeFactors.mp hp).1
  have hd := (h.pow_dvd_iff_le_factorization hn.ne').mpr (mem_range.mp hj : u.2+1 ≤ _)
  exact ⟨Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pow_pos h.pos),
    Nat.div_lt_self hn (Nat.one_lt_pow (Nat.succ_ne_zero _) h.one_lt)⟩

variable [CharZero K] {w : ι → ℕ → ℤ}

theorem uses_label (hn : 0 < n) (hz : IsPrimitiveRoot z n)
    (h : ¬ (n:ℤ) ∣ ∑ a ∈ range n, w i a) :
    ∃ u ∈ labels n, coeff n z (liftRows K w i) (freq n u) ≠ 0 := by
  by_contra he
  apply h
  let M := ∑ a ∈ range n, w i a
  change (n:ℤ) ∣ M
  rw [← Int.dvd_natAbs,Int.natCast_dvd_natCast]
  by_cases hm : M.natAbs = 0
  · simp [hm]
  rw [← Nat.factorization_prime_le_iff_dvd hn.ne' hm]
  intro p hp
  by_cases hd : p ∣ n
  · have hh (j : ℕ) (hj : j ∈ range (n.factorization p)) :
        coeff n z (fun a => (w i a:K)) (n / p^(j+1)) = 0 := by
      have hu : (⟨p,j⟩ : Σ _ : ℕ, ℕ) ∈ labels n :=
        mem_sigma.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩,hj⟩
      exact of_not_not fun hh => he ⟨_,hu,hh⟩
    have hv := places hn hz hp (w i) (fun j hj => mem_range.mp hj) hh
    rw [card_range,← Int.natCast_pow] at hv
    exact (hp.pow_dvd_iff_le_factorization hm).mp
      (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hv))
  · simp only [Nat.factorization_eq_zero_of_not_dvd hd,Nat.zero_le]

theorem shared (hn : 0 < n) (hz : IsPrimitiveRoot z n) {j : ι} (hne : i ≠ j)
    {k : ℕ} (hk : 0 < k) (hl : k < n)
    (hi : coeff n z (liftRows K w i) k ≠ 0)
    (hj : coeff n z (liftRows K w j) k ≠ 0) : ¬ Stable {i,j} n w := by
  rw [← lift_iff K]
  let a := fun u => if u = i then k else k*(n-1)
  have hi' : a i = k := by simp [a]
  have hj' : a j = k*(n-1) := by simp [a,hne.symm]
  apply use_modes hn hz a
  · intro u hu
    rcases mem_insert.mp hu with rfl|h
    · rwa [hi']
    · rw [mem_singleton.mp h,hj']
      exact unit_active hn hz (w j) k hj (minus_one hn)
  · rw [sum_insert (by simp [hne] : i ∉ ({j} : Finset ι)),sum_singleton,hi',hj']
    refine ⟨k,?_⟩
    calc
      _ = (n-1+1)*k := by ring
      _ = _ := by rw [Nat.sub_add_cancel hn]
  · exact ⟨i,mem_insert_self ..,by rw [hi']; exact Nat.not_dvd_of_pos_of_lt hk hl⟩

theorem capacity (hn : 0 < n) (hz : IsPrimitiveRoot z n)
    (hm : ∀ i ∈ S, ¬ (n:ℤ) ∣ ∑ a ∈ range n, w i a)
    (hp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Stable {i,j} n w) : S.card ≤ bigOmega n := by
  have hx (i : ι) (hi : i ∈ S) := uses_label hn hz (hm i hi)
  choose! f hf he using hx
  rw [← labels_card]
  apply card_le_card_of_injOn f (fun i hi => hf i hi)
  intro i hi j hj h
  by_contra hne
  obtain ⟨hk,hl⟩ := freq_bounds hn (hf i hi)
  have hv := he j hj
  rw [← h] at hv
  exact shared hn hz hne hk hl (he i hi) hv (hp i hi j hj hne)

end LocalTransfer.Dyadic.Profile.Words
