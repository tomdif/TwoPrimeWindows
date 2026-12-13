module
public import TwoPrimeWindows.FactorSpectrum
public import TwoPrimeWindows.ReturnCompletion

/-!
# Numerical bounds for the uncertainty in one step

Use the same wide calibration with the larger multiplier limit b.
The extra sparse losses fit inside a second copy of the old bound.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor

open Scale

variable {s d b D B : ℕ}

lemma extra (s d b D B : ℕ) :
    (wide s d b D B).R ≤ (wide s d b D B).T*(wide s d b D B).H := by
  change 16*(32*s)*d ≤ 16*d*(128*(32*s))
  rw [show 16*d*(128*(32*s)) = 128*(16*(32*s)*d) by ring]
  exact Nat.le_mul_of_pos_left _ (by decide)

lemma room (f : Fits s d (limit b) D B) (hb : 1 ≤ b) :
    20*b*(1+4*(wide s d (limit b) D B).correctionCost d (limit b)) ≤
      (wide s d (limit b) D B).v := by
  apply le_trans _ f.prefix_room
  have h : 2*b ≤ limit b := by
    unfold limit
    rw [Nat.mul_comm 2]
    exact Nat.mul_le_mul_left b (by omega)
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 20 h))
  rw [show 20*(2*b) = 20*b*2 by ring,mul_assoc (20*b)]
  exact Nat.mul_le_mul_left _ (by omega)

lemma budget_energy (f : Fits s d (limit b) D B) (hb : 1 ≤ b) :
    8*((wide s d (limit b) D B).a*scale b)*d +
      2*(wide s d (limit b) D B).bound d ≤ (↑(X s^22:ℕ):ℝ) := by
  have h := X_min f.large
  have ha : 8*(32*(32*s))*d ≤ X s ^ 7 := by
    have hc : 512 ≤ X s := by omega
    rw [show 8*(32*(32*s))*d = 512*(16*s*d) by ring,pow_succ']
    exact Nat.mul_le_mul hc f.mult
  have hs : (2*b+1)^2 ≤ X s ^ 4 :=
    (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hb) _).trans f.square
  have hm : 8*(32*(32*s)*(2*b+1)^2)*d ≤ X s^18 := by
    rw [show 8*(32*(32*s)*(2*b+1)^2)*d = (8*(32*(32*s))*d)*(2*b+1)^2 by ring]
    apply (Nat.mul_le_mul ha hs).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (X_pos s) (by decide)
  have h₁ : 3*X s^18 ≤ X s^22 :=
    (Nat.mul_le_mul_right _ (by omega : 3 ≤ X s)).trans
      ((pow_succ' (X s) 18).symm.le.trans
        (Nat.pow_le_pow_right (X_pos s) (by decide : 19 ≤ 22)))
  change 8*(32*((↑(32*s:ℕ)):ℝ)*scale b)*d+_ ≤ _
  unfold scale
  exact_mod_cast (show 8*(32*(32*s)*(2*b+1)^2)*d+2*(wide s d (limit b) D B).bound d ≤
    X s ^ 22 by have := f.wide_bound; omega)

end Factor

end
end TwoPrimeWindows.Returns
