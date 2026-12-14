module
public import TwoPrimeWindows.WindowPeriod

/-!
# Sliding a block without wrapping

The phase convention takes t to t+a. To start the window at h,
set the phase to q-h+1. The two endpoints are included and excluded
in that order.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Windows

open Finset
open scoped Classical

variable {t u d q m h : ℕ}

lemma initial (hu : d < q) :
    (0 < (t+1)%q ∧ (t+1)%q ≤ d) ↔ t%q < d := by
  have ht := Nat.mod_lt t (show 0 < q by omega)
  rw [show (t+1)%q = (t%q+1)%q by simp]
  rcases eq_or_ne (t%q+1) q with he|he
  · rw [he,Nat.mod_self]
    omega
  · rw [Nat.mod_eq_of_lt (show t%q+1 < q by omega)]
    omega

theorem shifted (hu : d < q) (hh : h + d ≤ q) :
    (0 < (t+(q-h+1))%q ∧ (t+(q-h+1))%q ≤ d) ↔ h ≤ t%q ∧ t%q < h + d := by
  have ht := Nat.mod_lt t (show 0 < q by omega)
  rw [← add_assoc,initial hu,show (t+(q-h))%q = (t%q+(q-h))%q by simp]
  by_cases he : h ≤ t%q
  · rw [show t%q+(q-h) = t%q-h+q by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (show t%q-h < q by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (show t%q+(q-h) < q by omega)]
    omega

lemma twice_le_period (hd : d ∣ q) (hu : d < q) : d+d ≤ q := by
  obtain ⟨k,rfl⟩ := hd
  rcases k with _|(_|k)
  · simp at hu
  · simp at hu
  · simp only [Nat.mul_succ]
    omega

lemma two_remainders (hm : ¬m ∣ d) (ht : t < d+d) (hu : u < d)
    (he : t ≡ u [MOD d]) (hf : t ≡ u [MOD m]) : t = u := by
  by_cases hd : t < d
  · exact he.eq_of_lt_of_lt hd hu
  · have hv : t-d ≡ u [MOD d] := by
      rw [Nat.ModEq,← Nat.mod_eq_sub_mod (by omega : d ≤ t)]
      exact he
    have hh := hv.eq_of_lt_of_lt (by omega) hu
    have hg : t ≡ u+d [MOD m] := by rw [show u+d = t by omega]
    exact (hm (Nat.add_modEq_left_iff.mp (hg.symm.trans hf))).elim

end LocalTransfer.Dyadic.Profile.Windows
