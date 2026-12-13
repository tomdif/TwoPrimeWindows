module
public import TwoPrimeWindows.ReturnGame
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# A finite weighted spectrum and its damping factors

The signal at a position takes values in the closed unit interval.
The score uses only a product and an integer exponent. This part
of the argument does not require a Fourier representation.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

structure Spectrum (κ : Type*) where
  modes : Finset κ
  weight : κ → ℝ
  signal : κ → ℕ → ℝ
  nonneg : ∀ k ∈ modes, 0 ≤ weight k
  total : ∑ k ∈ modes, weight k ≤ 1
  range : ∀ k j, 0 ≤ signal k j ∧ signal k j ≤ 1

namespace Spectrum

variable {κ : Type*} (S : Spectrum κ) {U V : Finset ℕ} {t q : ℕ} {E : ℝ}

def energy (U : Finset ℕ) (k : κ) := ∑ j ∈ U, S.signal k j

def damping (U : Finset ℕ) (k : κ) := ∏ j ∈ U, (1-S.signal k j/2)

def mass (U : Finset ℕ) (t : ℕ) (k : κ) := S.weight k * S.damping U k ^ t

def score (U : Finset ℕ) (t : ℕ) := ∑ k ∈ S.modes, S.mass U t k

def high (U : Finset ℕ) (E : ℝ) := S.modes.filter fun k => E < S.energy U k

def low (U : Finset ℕ) (E : ℝ) := S.modes.filter fun k => S.energy U k ≤ E

@[simp] lemma mem_high {k : κ} : k ∈ S.high U E ↔ k ∈ S.modes ∧ E < S.energy U k := by
  simp [high]

@[simp] lemma mem_low {k : κ} : k ∈ S.low U E ↔ k ∈ S.modes ∧ S.energy U k ≤ E := by
  simp [low]

lemma energy_mono (h : U ⊆ V) (k : κ) : S.energy U k ≤ S.energy V k :=
  sum_le_sum_of_subset_of_nonneg h (fun j _ _ => (S.range k j).1)

lemma energy_nonneg (U : Finset ℕ) (k : κ) : 0 ≤ S.energy U k :=
  sum_nonneg fun j _ => (S.range k j).1

lemma factor (k : κ) (j : ℕ) :
    0 < 1-S.signal k j/2 ∧ 1-S.signal k j/2 ≤ 1 := by
  obtain ⟨hl,hh⟩ := S.range k j
  constructor <;> linarith

lemma damping_pos (U : Finset ℕ) (k : κ) : 0 < S.damping U k :=
  prod_pos fun j _ => (S.factor k j).1

lemma damping_le_one (U : Finset ℕ) (k : κ) : S.damping U k ≤ 1 :=
  prod_le_one₀ (fun j _ => (S.factor k j).1.le) (fun j _ => (S.factor k j).2)

lemma damping_anti (h : U ⊆ V) (k : κ) : S.damping V k ≤ S.damping U k := by
  have he : S.damping (V \ U) k * S.damping U k = S.damping V k := prod_sdiff h
  rw [← he]
  exact mul_le_of_le_one_left (S.damping_pos ..).le (S.damping_le_one ..)

lemma damping_energy (U : Finset ℕ) (k : κ) :
    S.damping U k * (1+S.energy U k/2) ≤ 1 := by
  induction U using Finset.induction_on with
  | empty => simp [damping,energy]
  | @insert j U hj ih =>
    have he : S.energy (insert j U) k = S.signal k j + S.energy U k := sum_insert hj
    have hd : S.damping (insert j U) k = (1-S.signal k j/2)*S.damping U k := prod_insert hj
    rw [he,hd,mul_comm _ (S.damping U k),mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (S.damping_pos U k).le) ih
    have h₁ := mul_nonneg (S.range k j).1 (S.energy_nonneg U k)
    nlinarith only [h₁,sq_nonneg (S.signal k j)]

lemma damping_small {k : κ} (h : 30 ≤ S.energy U k) : S.damping U k ≤ 1/16 := by
  have hh := mul_le_mul_of_nonneg_left h (S.damping_pos U k).le
  linarith only [hh,S.damping_energy U k]

lemma mass_nonneg (U : Finset ℕ) (t : ℕ) {k : κ} (hk : k ∈ S.modes) :
    0 ≤ S.mass U t k := mul_nonneg (S.nonneg k hk) (pow_nonneg (S.damping_pos ..).le t)

lemma mass_le (U : Finset ℕ) (t : ℕ) {k : κ} (hk : k ∈ S.modes) :
    S.mass U t k ≤ S.weight k :=
  mul_le_of_le_one_right (S.nonneg k hk)
    (pow_le_one₀ (S.damping_pos ..).le (S.damping_le_one ..))

lemma mass_compare (h : U ⊆ V) (hq : t ≤ q) {k : κ} (hk : k ∈ S.modes) :
    S.mass V q k ≤ S.mass U t k := by
  apply mul_le_mul_of_nonneg_left _ (S.nonneg k hk)
  exact (pow_le_pow_of_le_one (S.damping_pos ..).le (S.damping_le_one ..) hq).trans
    (pow_le_pow_left₀ (S.damping_pos ..).le (S.damping_anti h k) _)

lemma score_compare (h : U ⊆ V) (hq : t ≤ q) : S.score V q ≤ S.score U t :=
  sum_le_sum fun _ hk => S.mass_compare h hq hk

lemma split_score (U : Finset ℕ) (t : ℕ) (E : ℝ) :
    S.score U t = (∑ k ∈ S.high U E, S.mass U t k) + ∑ k ∈ S.low U E, S.mass U t k := by
  unfold high low score
  rw [sum_filter,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rcases lt_or_ge E (S.energy U k) with h|h
  · simp [h,not_le.mpr h]
  · simp [h,not_lt.mpr h]

lemma low_mono (h : U ⊆ V) (E : ℝ) :
    ∑ k ∈ S.low V E, S.weight k ≤ ∑ k ∈ S.low U E, S.weight k := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk
    obtain ⟨hm,he⟩ := (S.mem_low).mp hk
    exact (S.mem_low).mpr ⟨hm,(S.energy_mono h k).trans he⟩
  · exact fun k hk _ => S.nonneg k ((S.mem_low).mp hk).1

lemma score_tail (U : Finset ℕ) (t : ℕ) (he : 30 ≤ E) :
    S.score U t ≤ (1/2)^t + ∑ k ∈ S.low U E, S.weight k := by
  rw [S.split_score U t E]
  apply add_le_add
  · calc
      _ ≤ ∑ k ∈ S.high U E, S.weight k * (1/2)^t := by
        apply sum_le_sum
        intro k hk
        obtain ⟨hm,hh⟩ := S.mem_high.mp hk
        apply mul_le_mul_of_nonneg_left _ (S.nonneg _ hm)
        exact pow_le_pow_left₀ (S.damping_pos ..).le
          ((S.damping_small (he.trans hh.le)).trans (by norm_num)) _
      _ = (∑ k ∈ S.high U E, S.weight k) * (1/2)^t := (sum_mul ..).symm
      _ ≤ _ := mul_le_of_le_one_left (by positivity)
        ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun k hk _ => S.nonneg k hk)).trans S.total)
  · exact sum_le_sum fun k hk => S.mass_le _ _ (S.mem_low.mp hk).1

end Spectrum
end
end TwoPrimeWindows.Returns
