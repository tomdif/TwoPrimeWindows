module
public import TwoPrimeWindows.ReturnCalibration

/-!
# Paying for all deletions

We bound the counts of runs and trims separately. Their product has
the scale X^8 s^4, which fixes the power of the logarithm.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Scale
variable {s d b D B : ℕ}

def Y (s : ℕ) := X s ^ 4 * s ^ 3
def Z (s : ℕ) := X s ^ 4 * s

lemma s_le_Z (s : ℕ) : s ≤ Z s := Nat.le_mul_of_pos_left _ (Nat.pow_pos (X_pos s))

lemma Z_le_Y (s : ℕ) : Z s ≤ Y s :=
  Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) s)

lemma X4_le_Z (hs : 12 ≤ s) : X s ^ 4 ≤ Z s :=
  Nat.le_mul_of_pos_right _ (by omega)

lemma Fits.singles (p : Fits s d b D B) :
    (budget s d b D B).singles d ≤ 10000000000 * Y s := by
  have h := p.large
  have hz : 1 ≤ Y s := le_trans (by omega : 1 ≤ s) ((s_le_Z s).trans (Z_le_Y s))
  have hs : 2*(128*s)+1 ≤ 257*s := by omega
  have hu : d*(64*s)*(256*b^2*s) ≤ 16384*(X s^4)*s^2 := by
    calc
      _ = 16384*(d*b^2)*s^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ p.product)
  simp only [budget,Budget.singles]
  calc
    _ ≤ 2048*(16*s*(16384*(X s^4)*s^2)+257*s*(16384*(X s^4)*s^2)+Y s) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul_left _ hu) (Nat.mul_le_mul hs hu)) hz)
    _ = 9160361984 * Y s := by unfold Y; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

lemma Fits.runs (p : Fits s d b D B) :
    (budget s d b D B).runs d ≤ 11000000000 * Y s := by
  have hs := p.large
  have hh : 1 ≤ Y s := le_trans (by omega : 1 ≤ s) ((s_le_Z s).trans (Z_le_Y s))
  have ht : (16*d+1)*(256*b^2*s) ≤ 4352 * Y s := by
    have hd := p.dim
    calc
      _ ≤ (17*d)*(256*b^2*s) := Nat.mul_le_mul_right _ (by omega)
      _ = 4352*(d*b^2*s) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right s p.product).trans (Z_le_Y s))
  have hu := p.singles
  rw [Budget.runs]
  change 1 + (budget s d b D B).singles d + (16*d+1)*(256*b^2*s) ≤ _
  omega

lemma Fits.cheap (p : Fits s d b D B) :
    16*s*d*(X s^2*(256*b^2*s)) ≤ 4096*(Y s * Z s) := by
  have hs : d*b^2*s^2 ≤ Y s :=
    Nat.mul_le_mul p.product (Nat.pow_le_pow_right (lt_of_lt_of_le
      (by decide : 0 < 12) p.large) (by decide))
  have hm : X s ^ 2 ≤ Z s := (Nat.pow_le_pow_right (X_pos s) (by decide : 2 ≤ 4)).trans
    (X4_le_Z p.large)
  apply le_trans _ (Nat.mul_le_mul_left 4096 (Nat.mul_le_mul hs hm))
  exact le_of_eq (by ring)

lemma Fits.moderate (p : Fits s d b D B) :
    16*d*(2*(128*s)*(budget s d b D B).runs d + (128*s+1)*(256*b^2*s)) ≤
    (4096*11000000000+2064*256)*(Y s*Z s) := by
  have hs := p.large
  have ht : 16*d*(2*(128*s)) ≤ 4096*Z s := by
    apply le_trans _ (Nat.mul_le_mul_left 4096 (Nat.mul_le_mul_right s p.dim_le))
    exact le_of_eq (by ring)
  have hu : 16*d*(128*s+1) ≤ 2064*Z s := by
    calc
      _ ≤ 16*X s^4*(129*s) := Nat.mul_le_mul (Nat.mul_le_mul_left _ p.dim_le) (by omega)
      _ = _ := by unfold Z; ring
  have hv : 256*b^2*s ≤ 256*Y s := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right s p.square).trans (Z_le_Y s))
  rw [mul_add,← mul_assoc,← mul_assoc (16*d) (128*s+1)]
  apply (Nat.add_le_add (Nat.mul_le_mul ht p.runs) (Nat.mul_le_mul hu hv)).trans
  exact le_of_eq (by ring)

lemma Fits.regular (p : Fits s d b D B) :
    (2*D+1)*(128*s*(budget s d b D B).runs d) +
      (budget s d b D B).singles d * (128*s+1) ≤
    (384*11000000000+10000000000*129)*(Y s*Z s) := by
  have hd := p.deg
  have hh := p.large
  have hs := s_le_Z s
  have ht : (2*D+1)*(128*s) ≤ 384*Z s := by
    calc
      _ ≤ 3*X s^4*(128*s) := Nat.mul_le_mul_right _ (by have := p.degree_le; omega)
      _ = _ := by unfold Z; ring
  rw [← mul_assoc (2*D+1)]
  apply (Nat.add_le_add (Nat.mul_le_mul ht p.runs)
    (Nat.mul_le_mul p.singles (show 128*s+1 ≤ 129*Z s by omega))).trans
  exact le_of_eq (by ring)

theorem Fits.paid (p : Fits s d b D B) :
    (budget s d b D B).bound d < (budget s d b D B).v := by
  have hs := p.large
  have hz := s_le_Z s
  have hy := Z_le_Y s
  have hp : 0 < Y s * Z s := Nat.mul_pos (by omega) (by omega)
  have hb : 128*s+D ≤ 129*(Y s*Z s) := by
    have hd := p.degree_le.trans (X4_le_Z hs)
    have : Z s ≤ Y s*Z s := Nat.le_mul_of_pos_left _ (by omega)
    omega
  rw [Budget.bound,Budget.cost]
  change 128*s+D+(16*s*d*(X s^2*(256*b^2*s)) +
    16*d*(2*(128*s)*(budget s d b D B).runs d + (128*s+1)*(256*b^2*s)) +
    (2*D+1)*(128*s*(budget s d b D B).runs d) +
    (budget s d b D B).singles d*(128*s+1)) < length s
  rw [show length s = 10^14*(Y s*Z s) by unfold length Y Z; ring]
  have h₁ := p.cheap
  have h₂ := p.moderate
  have h₃ := p.regular
  omega

/-- Simultaneous return with an explicit length, for every sequence
of integer multipliers between two and the stated bound. -/
theorem return_at_scale {x : ℕ → Fin d → ℝ} {e r : ℕ}
    (hd : 1 ≤ d) (hr : 1 ≤ r) (he : 4*r ≤ 2^e) (hs : 12 ≤ s)
    (o : Orbit x b) (h : b^2 * Trig.width r ((e+6)*d) ≤ (X s)^4) :
    ∃ A ⊆ range (length s), A.Nonempty ∧ ∀ i, circleDist (pointSum x A i) < 1/(r:ℝ) := by
  have hb : 1 ≤ b := le_trans (by decide : 1 ≤ 2) ((o.lo 0).trans (o.hi 0))
  have hp : 0 < 16*r^4 := Nat.mul_pos (by decide) (Nat.pow_pos hr)
  have hfit : Fits s d b ((e+6)*d) (Trig.width r ((e+6)*d)) :=
    ⟨hs,hd,hb,Nat.le_mul_of_pos_left _ (by omega),
      Nat.le_mul_of_pos_left _ hp,h⟩
  exact Budget.find_return hfit.valid o hd hr he rfl rfl hfit.paid

end Scale

end
end TwoPrimeWindows.Returns
