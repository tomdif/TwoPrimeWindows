module
public import TwoPrimeWindows.ReturnTheorem
public import TwoPrimeWindows.TreeDetector

/-!
# Marked positions and grid detectors

Digits are numbered from zero at the units place. A marked position
can contain any digit except the largest. An unmarked position is free.
We use both the integral half-open test and the closed circle test.
-/
@[expose] public section
namespace TwoPrimeWindows.Marked

open Finset TwoPrimeWindows.Returns LocalTransfer.Dyadic.Profile.Tree
noncomputable section
variable {s v i j p k n u d H t : ℕ} {M U A : Finset ℕ}

/-- The leading digit of the last p+1 digits is smaller than s−1. -/
def Allowed (s : ℕ) (M : Finset ℕ) (k : ℕ) :=
  ∀ p ∈ M, k % s^(p+1) < (s-1)*s^p

def Covers (s v : ℕ) (M U : Finset ℕ) :=
  ∀ k, 0 < k → k < s^v → Allowed s M k → ∃ u ∈ U, Detects s (s^v) k u

def RealCover (s v : ℕ) (M : Finset ℕ) (y : Fin d → ℝ) :=
  ∀ k, 0 < k → k < s^v → Allowed s M k → ∃ i, 1/(s:ℝ) ≤ circleDist (k*y i)

/-- Every H+1 successive positions contain a mark. -/
def Spans (v H : ℕ) (M : Finset ℕ) :=
  ∀ j, j+H < v → ∃ p ∈ M, j ≤ p ∧ p ≤ j+H

/-- One entire interval of H digits is unrestricted. -/
def Free (v H : ℕ) (M : Finset ℕ) :=
  ∃ i, i+H ≤ v ∧ ∀ p ∈ M, p < i ∨ i+H ≤ p

def weight (s v p : ℕ) := s^(v-1-p)

lemma moved (h : p < v) (s k : ℕ) :
    phase (s^v) k (weight s v p) = weight s v p * (k % s^(p+1)) := by
  have he : s^v = weight s v p * s^(p+1) := by
    rw [weight,← pow_add,show v-1-p+(p+1)=v by omega]
  rw [phase,he,Nat.mul_mod_mul_left]

lemma digit (hs : 1 ≤ s) : Allowed s M k ↔ ∀ p ∈ M, k / s^p % s < s-1 := by
  have hp : 0 < s := hs
  simp only [Allowed,pow_succ,← Nat.mod_mul_right_div_self,Nat.div_lt_iff_lt_mul (Nat.pow_pos hp)]

lemma digit_normal (hp : p < v) (s : ℕ) : s^v = s*(weight s v p*s^p) := by
  rw [weight,← pow_add,← pow_succ',show v-1-p+p+1=v by omega]

lemma move_small (hs : 3 ≤ s) (hm : M ⊆ range v) (hp : p ∈ M)
    (hk : Allowed s M k) :
    s*phase (s^v) k (weight s v p) < (s-1)*s^v := by
  have hpv := mem_range.mp (hm hp)
  have hs' : 0 < s := by omega
  have hw : 0 < weight s v p := Nat.pow_pos hs'
  rw [moved hpv,digit_normal hpv s]
  apply (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (hk p hp) hw) hs').trans_le
  exact le_of_eq (by ring)

lemma first_digit (hk : 0 < k) (hv : k < s^v) :
    ∃ i < v, s^i ∣ k ∧ ¬ s^(i+1) ∣ k := by
  have hh : ¬ s^v ∣ k := fun h => hv.not_ge (Nat.le_of_dvd hk h)
  have he : ∃ i, ¬ s^i ∣ k := ⟨v,hh⟩
  have ha := Nat.find_spec he
  have hb := Nat.find_min' he hh
  have hp : Nat.find he ≠ 0 := fun h => by rw [h,pow_zero] at ha; exact ha (one_dvd _)
  refine ⟨Nat.find he - 1,by omega,?_,?_⟩
  · by_contra hn
    exact Nat.find_min he (by omega : Nat.find he - 1 < Nat.find he) hn
  · rw [Nat.sub_add_cancel (by omega)]
    exact ha

lemma digit_weight (hs : 0 < s) (hlo : s^i ∣ k) (hhi : ¬s^(i+1) ∣ k)
    (hi : i ≤ p) (hp : p < v) (hg : p < i+t) :
    s^v ≤ s^t * phase (s^v) k (weight s v p) := by
  have hn : 0 < k % s^(p+1) := Nat.pos_of_ne_zero (fun h =>
    hhi ((Nat.pow_dvd_pow _ (by omega : i+1 ≤ p+1)).trans (Nat.dvd_of_mod_eq_zero h)))
  have hq : s^i ∣ k % s^(p+1) := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow s (by omega)),
      Nat.mod_eq_zero_of_dvd hlo]
  rw [moved hp]
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_of_dvd hn hq)))
  rw [weight,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right hs (by omega)

end
end TwoPrimeWindows.Marked
