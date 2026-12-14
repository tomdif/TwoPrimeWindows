module
public import TwoPrimeWindows.RowExpansion
public import TwoPrimeWindows.RegisterSums
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Joint overlap under translations of a finite abelian group

A varying joint sum is equivalent to a zero sum of active characters
in which at least one character is nontrivial. No choice of a cyclic
decomposition of the time group enters this test.
-/
@[expose] public section
noncomputable section
namespace LocalTransfer.Dyadic.Profile.Registers

open Finset
open scoped Classical

open RowExpansion

variable {G : Type*} [AddCommGroup G] [Fintype G]
  {ι : Type*} {S : Finset ι} {F : ι → G → ℂ}

/-- Fourier sum with no normalizing factor. -/
def coeff (f : G → ℂ) (k : AddChar G ℂ) : ℂ :=
  ∑ x, f x * k (-x)

theorem synthesize (f : G → ℂ) (t : G) :
    (Fintype.card G : ℂ) * f t = ∑ k : AddChar G ℂ, coeff f k * k t := by
  simp only [coeff,sum_mul,mul_assoc,← AddChar.map_add_eq_mul]
  rw [sum_comm]
  simp only [← mul_sum,AddChar.sum_apply_eq_ite,neg_add_eq_zero]
  simp [mul_comm]

theorem isolate (f : G → ℂ) (k : AddChar G ℂ) (t : G) :
    coeff f k * k t = ∑ b, k (-b) * f (t+b) := by
  rw [coeff,sum_mul,eq_comm]
  apply Fintype.sum_equiv (Equiv.addLeft t)
  intro b
  simp only [show Equiv.addLeft t b = t+b from rfl,mul_assoc,← AddChar.map_add_eq_mul]
  rw [show -(t+b)+t = -b by abel,mul_comm]

lemma mode_corr (k : ι → AddChar G ℂ) (a : ι → G) :
    corr S univ (fun i t => k i t) a =
      (if ∑ i ∈ S, k i = 0 then (Fintype.card G : ℂ) else 0) * ∏ i ∈ S, k i (a i) := by
  rw [← AddChar.sum_eq_ite, sum_mul]
  exact sum_congr rfl fun _ _ => by
    simp only [AddChar.map_add_eq_mul,prod_mul_distrib,AddChar.sum_apply]

theorem mode_varies (k : ι → AddChar G ℂ) :
    ¬ Fixed S univ (fun i t => k i t) ↔
      (∑ i ∈ S, k i = 0) ∧ ∃ i ∈ S, k i ≠ 0 := by
  constructor
  · intro h
    constructor
    · by_contra he
      exact h fun a b => by simp [mode_corr,he]
    · by_contra! he
      apply h
      have hu (a : ι → G) : (∏ i ∈ S, k i (a i)) = 1 :=
        prod_eq_one fun i hi => by rw [he i hi,AddChar.zero_apply]
      intro a b
      rw [mode_corr,mode_corr,hu,hu]
  · rintro ⟨hs,i,hi,hk⟩ hf
    obtain ⟨x,hx⟩ := AddChar.ne_zero_iff.mp hk
    let b := fun j => if j = i then x else 0
    have he : (∏ j ∈ S, k j (b j)) = k i x := by
      rw [prod_eq_single_of_mem i hi]
      · simp [b]
      · exact fun j _ hj => by simp [b,hj]
    have hv := hf (fun _ => 0) b
    rw [mode_corr,mode_corr,he] at hv
    simp only [hs,↓reduceIte,AddChar.map_zero_eq_one,prod_const_one] at hv
    exact hx (mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') hv.symm)

theorem varies_iff :
    ¬ Fixed S univ F ↔ ∃ k : ι → AddChar G ℂ,
      (∀ i ∈ S, coeff (F i) (k i) ≠ 0) ∧ (∑ i ∈ S, k i = 0) ∧ ∃ i ∈ S, k i ≠ 0 := by
  constructor
  · intro hf
    have ha : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    obtain ⟨k,hk,he⟩ := vary (U := univ) (G := fun _ (k : AddChar G ℂ) t => k t)
      (C := fun i => coeff (F i)) hf fun i _ => ⟨_,ha,synthesize (F i)⟩
    exact ⟨k,fun i hi => (hk i hi).2,(mode_varies k).mp he⟩
  · rintro ⟨k,hk,hs,he⟩
    have hv := (mode_varies k).mpr ⟨hs,he⟩
    obtain ⟨a,_,ha⟩ := vary (U := univ) (C := fun i b => k i (-b))
      (G := fun i b t => F i (t+b)) hv
      (fun i hi => ⟨_,hk i hi,isolate (F i) (k i)⟩)
    intro hf
    apply ha
    intro b c
    simpa only [corr,add_assoc] using hf (fun i => b i + a i) (fun i => c i + a i)

def liftRows (w : ι → G → ℤ) (i : ι) (x : G) : ℂ := w i x

theorem stable_iff {w : ι → G → ℤ} :
    Stable S w ↔ Fixed S univ (liftRows w) := by
  have h (a : ι → G) : (corrInt S w a : ℂ) = corr S univ (liftRows w) a := by
    simp [corrInt,corr,liftRows]
  constructor
  · exact fun hs a b => by rw [← h,← h,hs a b]
  · intro hs a b
    apply Int.cast_injective (α := ℂ)
    rw [h,h,hs a b]

end LocalTransfer.Dyadic.Profile.Registers
