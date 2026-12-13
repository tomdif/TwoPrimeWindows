module
public import TwoPrimeWindows.CostPowerGap

/-!
# Adding a modulus between successive scales

A short arithmetic progression gives nine coprime candidates.
One cannot divide the next designated cut. A smaller test also
prevents the new modulus itself from being a cut.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Cost

open Finset
open scoped Classical

namespace Insertions

variable {Q : Set ℕ} {G X D i j p r : ℕ}

/-- Nine candidates, before multiplication by the prescribed divisor. -/
def candidate (D X i : ℕ) := 1 + D*(X+i)

lemma coprime (D X i : ℕ) : Nat.Coprime (candidate D X i) D :=
  (Nat.coprime_add_mul_left_left ..).mpr (by simp)

lemma pair (hD : (8:ℕ).factorial ∣ D) (X : ℕ) (hi : i < j) (hj : j < 9) :
    Nat.Coprime (candidate D X i) (candidate D X j) := by
  have hd : j-i ∣ D := dvd_trans (Nat.dvd_factorial (by omega) (by omega)) hD
  have he : candidate D X j = D*(j-i)+candidate D X i := by
    unfold candidate
    rw [show X+j = (X+i)+(j-i) by omega,Nat.mul_add D (X+i)]
    omega
  rw [he,Nat.coprime_add_self_right]
  exact (coprime D X i).mul_right (Nat.Coprime.of_dvd_right hd (coprime D X i))

lemma candidate_large (hd : 0 < D) (X i : ℕ) : X < candidate D X i := by
  have := Nat.le_mul_of_pos_left (X+i) hd
  unfold candidate
  omega

lemma one_missing (hD : (8:ℕ).factorial ∣ D) (hd : 0 < D) (hx : 1 < X)
    (hp : 0 < p) (hl : p ≤ X^8) : ∃ i < 9, ¬ candidate D X i ∣ p := by
  by_contra! hn
  have h (i : ℕ) (hi : i ≤ 9) : ∃ z, z ∣ p ∧ X^i ≤ z ∧
      ∀ j, i ≤ j → j < 9 → Nat.Coprime z (candidate D X j) := by
    induction i with
    | zero => exact ⟨1,one_dvd _,le_rfl,fun _ _ _ => by simp⟩
    | succ i ih =>
      obtain ⟨z,hz,hz',hh⟩ := ih (by omega)
      refine ⟨z*candidate D X i,(hh i le_rfl hi).mul_dvd_of_dvd_of_dvd hz (hn i hi),?_,?_⟩
      · rw [pow_succ]
        exact Nat.mul_le_mul hz' (candidate_large hd X i).le
      · intro j h₁ h₂
        exact (hh j (by omega) h₂).mul_left (pair hD X h₁ h₂)
  obtain ⟨z,hz,he,_⟩ := h 9 le_rfl
  exact (Nat.pow_lt_pow_right hx (show 8 < 9 by decide)).not_ge
    (he.trans ((Nat.le_of_dvd hp hz).trans hl))

def overhead := 3*(8:ℕ).factorial

lemma upper (hg : 2 ≤ G) (hr : r ≤ G^2) (hr' : 0 < r) (hi : i < 9)
    (hx : overhead*G^3 ≤ X) :
    G*candidate (r*(8:ℕ).factorial) X i ≤ X^2 := by
  let D := r*(8:ℕ).factorial
  have hd : 0 < D := Nat.mul_pos hr' (Nat.factorial_pos _)
  have h₁ : 8 ≤ X := by
    have hm : 8 ≤ G^3 := (show 8 ≤ 2^3 by decide).trans (Nat.pow_le_pow_left hg _)
    exact hm.trans ((Nat.le_mul_of_pos_left _ (show 0 < overhead by decide)).trans hx)
  have h₂ := Nat.mul_le_mul_left D (show X+i ≤ X+X by omega)
  have h₃ := Nat.le_mul_of_pos_left X hd
  have h₄ : candidate D X i ≤ 3*D*X := by
    rw [Nat.mul_add D X X] at h₂
    unfold candidate
    rw [Nat.mul_assoc 3]
    omega
  calc
    _ ≤ G*(3*D*X) := Nat.mul_le_mul_left _ h₄
    _ = 3*(8:ℕ).factorial*(G*r)*X := by unfold D; ring
    _ ≤ 3*(8:ℕ).factorial*(G*G^2)*X :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr))
    _ = overhead*G^3*X := by unfold overhead; ring
    _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_right _ hx

/-- The added modulus blocks original cuts up to the next two scales.
An original test blocks it from being a cut itself. -/
structure Extra (Q : Set ℕ) (G X q : ℕ) : Prop where
  lower : X < q
  upper : q ≤ X^2
  keeps : G ∣ q
  earlier : ∃ r ∈ Q, r ≤ q ∧ ¬ r ∣ q
  blocks : ∀ r ∈ Q, r ≤ X^4 → ¬ q ∣ r

theorem choose_extra (hg : 2 ≤ G) (hx : overhead*G^3 ≤ X)
    (hc : ∀ Z ≥ G, ∃ r, Cut Q r ∧ Z < r ∧ r ≤ Z^2) :
    ∃ q, Extra Q G X q := by
  have hl : G^2 ≤ X := (Nat.pow_le_pow_right (by omega : 0 < G) (by decide : 2 ≤ 3)).trans
    ((Nat.le_mul_of_pos_left _ (show 0 < overhead by decide)).trans hx)
  have he : G ≤ X := (Nat.le_self_pow (by decide : 2 ≠ 0) G).trans hl
  have hx' : 1 < X := by omega
  obtain ⟨r,hr,hr',hb⟩ := hc G le_rfl
  obtain ⟨p,hp,hp',hu⟩ := hc (X^4) (he.trans (Nat.le_self_pow (by decide) X))
  let D := r*(8:ℕ).factorial
  have hd : 0 < D := Nat.mul_pos (by omega) (Nat.factorial_pos _)
  have hu' : p ≤ X^8 := by rw [← pow_mul] at hu; exact hu
  obtain ⟨i,hi,hn⟩ := one_missing (dvd_mul_left ..) hd hx' (by omega) hu'
  let q := G*candidate D X i
  have hq : X < q := (candidate_large hd X i).trans_le
    (Nat.le_mul_of_pos_left _ (by omega))
  refine ⟨q,hq,upper hg hb (by omega) hi hx,dvd_mul_right ..,
    ⟨r,hr.1,hb.trans (hl.trans hq.le),?_⟩,?_⟩
  · intro h
    have hs := Nat.Coprime.of_dvd_left (show r ∣ D from dvd_mul_right ..)
      (coprime D X i).symm
    exact hr'.not_ge (Nat.le_of_dvd (by omega) (hs.dvd_of_dvd_mul_right h))
  · intro t ht ht' ht''
    exact hn (dvd_trans (dvd_mul_left _ G) (dvd_trans ht'' (hp.2 t ht (ht'.trans hp'.le))))

end Insertions

end LocalTransfer.Dyadic.Profile.Cost
