module
public import TwoPrimeWindows.WordWave
public import TwoPrimeWindows.WordLinear

/-!
# Fourier criterion for joint shift invariance

Choose an active frequency at each row. Variation is equivalent to
a zero sum of the chosen frequencies with at least one nonconstant
frequency. The two directions follow from the same linearity lemma.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Words

open Finset
open scoped Classical

variable {K : Type*} [Field K] {ι : Type*} {S T : Finset ι} {n : ℕ}
  {F : ι → ℕ → K} {C : ι → ℕ → K} {G : ι → ℕ → ℕ → K}
  {i : ι} {z : K}

/-- Repeat the first n entries of every row. -/
def repeatRows (n : ℕ) (F : ι → ℕ → K) (i : ι) (t : ℕ) := F i (t%n)

lemma wave_corr (hz : IsPrimitiveRoot z n) (k a : ι → ℕ) :
    corr S n (fun i => wave z (k i)) a =
      (if n ∣ ∑ i ∈ S, k i then (n:K) else 0) * ∏ i ∈ S, wave z (k i) (a i) := by
  rw [← wave_sum hz,sum_mul]
  apply sum_congr rfl
  intro t _
  simp only [wave_add,prod_mul_distrib]
  simp only [wave,prod_pow_eq_pow_sum,sum_mul]

lemma wave_varies [CharZero K] (hn : 0 < n) (hz : IsPrimitiveRoot z n) (k : ι → ℕ) :
    ¬ Fixed S n (fun i => wave z (k i)) ↔
      (n ∣ ∑ i ∈ S, k i) ∧ ∃ i ∈ S, ¬ n ∣ k i := by
  constructor
  · intro hv
    constructor
    · by_contra hh
      exact hv fun a b => by simp [wave_corr hz,hh]
    · by_contra hh
      apply hv
      have he (a : ι → ℕ) : (∏ i ∈ S, wave z (k i) (a i)) = 1 := by
        apply prod_eq_one
        intro i hi
        have hd : n ∣ k i := of_not_not fun hn' => hh ⟨i,hi,hn'⟩
        exact (hz.pow_eq_one_iff_dvd _).mpr (dvd_mul_of_dvd_left hd _)
      intro a b
      rw [wave_corr hz,wave_corr hz,he,he]
  · rintro ⟨hd,i,hi,hk⟩ hf
    let b := fun j => if j = i then 1 else 0
    have he : (∏ j ∈ S, wave z (k j) (b j)) = z ^ (k i) := by
      rw [prod_eq_single_of_mem i hi]
      · simp [wave,b]
      · exact fun j _ hj => by simp [wave,b,hj]
    have hv := hf (fun _ => 0) b
    rw [wave_corr hz,wave_corr hz,he] at hv
    have hx : (n:K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    apply hk
    rw [← hz.pow_eq_one_iff_dvd]
    simp only [hd,↓reduceIte,wave,mul_zero,pow_zero,prod_const_one] at hv
    exact (mul_left_cancel₀ hx hv).symm

theorem find_modes [CharZero K] (hn : 0 < n) (hz : IsPrimitiveRoot z n)
    (hf : ¬ Fixed S n (repeatRows n F)) :
    ∃ k : ι → ℕ, (∀ i ∈ S, k i < n ∧ coeff n z (F i) (k i) ≠ 0) ∧
      (n ∣ ∑ i ∈ S, k i) ∧ ∃ i ∈ S, ¬ n ∣ k i := by
  have ha : (n:K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  obtain ⟨k,hk,he⟩ := vary (G := fun _ => wave z) (C := fun i => coeff n z (F i))
    hf fun i _ => ⟨n,ha,synthesize hn hz (F i)⟩
  exact ⟨k,hk,(wave_varies hn hz k).mp he⟩

theorem use_modes [CharZero K] (hn : 0 < n) (hz : IsPrimitiveRoot z n)
    (k : ι → ℕ) (hk : ∀ i ∈ S, coeff n z (F i) (k i) ≠ 0)
    (hs : n ∣ ∑ i ∈ S, k i) (he : ∃ i ∈ S, ¬ n ∣ k i) :
    ¬ Fixed S n (repeatRows n F) := by
  have hv := (wave_varies hn hz k).mpr ⟨hs,he⟩
  obtain ⟨a,_,ha⟩ := vary (C := fun i => wave z ((n-1)*k i))
    (G := fun i b t => repeatRows n F i (t+b)) hv
    (fun i hi => ⟨_,hk i hi,isolate hn hz (F i) (k i)⟩)
  intro hf
  apply ha
  intro b c
  simpa only [corr,add_assoc] using hf (fun i => b i + a i) (fun i => c i + a i)

theorem varies_iff [CharZero K] (hn : 0 < n) (hz : IsPrimitiveRoot z n) :
    ¬ Fixed S n (repeatRows n F) ↔
      ∃ k : ι → ℕ, (∀ i ∈ S, k i < n ∧ coeff n z (F i) (k i) ≠ 0) ∧
        (n ∣ ∑ i ∈ S, k i) ∧ ∃ i ∈ S, ¬ n ∣ k i := by
  refine ⟨find_modes hn hz,?_⟩
  rintro ⟨k,hk,hs,ht⟩
  exact use_modes hn hz k (fun i hi => (hk i hi).2) hs ht

end LocalTransfer.Dyadic.Profile.Words
