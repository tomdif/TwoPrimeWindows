module
public import TwoPrimeWindows.ReturnBudget

/-!
# Numerical parameters for the return theorem

Let X = 2^s with X at least 4096. The proposed orbit length is
10^14 X^8 s^4. All estimates use integer powers and elementary
comparisons. We keep the dependence on the dimension explicit.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Scale

def X (s : ℕ) := 2^s

def length (s : ℕ) := 10^14 * (X s)^8 * s^4

def budget (s d b D B : ℕ) : Budget where
  v := length s
  D := D
  B := B
  H := 128*s
  m := X s
  R := 16*s*d
  T := 16*d
  U := 256*b^2*s
  u := 64*s
  w := 16*s
  L := 256*b^2*s
  E := 256*(s:ℝ)
  a := 32*(s:ℝ)
  δ := 1/(X s:ℝ)^64
  ε := 1/(X s:ℝ)^32

structure Fits (s d b D B : ℕ) : Prop where
  large : 12 ≤ s
  dim : 1 ≤ d
  base : 1 ≤ b
  degree : d ≤ D
  width : D ≤ B
  room : b^2*B ≤ (X s)^4

variable {s d b D B : ℕ}

lemma pow_X (n s : ℕ) : 2^(n*s) = (X s)^n := by rw [Nat.mul_comm,pow_mul,X]

lemma X_min (hs : 12 ≤ s) : 4096 ≤ X s :=
  Nat.pow_le_pow_right (by decide : 0 < 2) hs

lemma X_pos (s : ℕ) : 0 < X s := Nat.pow_pos (by decide)

lemma X_ge (s : ℕ) : s ≤ X s := Nat.lt_two_pow_self.le

lemma length_lt (hs : 12 ≤ s) : length s < (X s)^16 := by
  have hx := X_min hs
  have hp : 0 < s := by omega
  have ht : 10^14 < (X s)^4 := lt_of_lt_of_le
    (by decide : 10^14 < (4096:ℕ)^4) (Nat.pow_le_pow_left hx _)
  calc
    length s < (X s)^4 * (X s)^8 * (X s)^4 := by
      unfold length
      have : s < X s := Nat.lt_two_pow_self
      gcongr
    _ = _ := by ring

lemma Fits.deg (p : Fits s d b D B) : 1 ≤ D := p.dim.trans p.degree

lemma Fits.square (p : Fits s d b D B) : b^2 ≤ (X s)^4 :=
  (Nat.le_mul_of_pos_right _ (p.deg.trans p.width)).trans p.room

lemma Fits.base_le (p : Fits s d b D B) : b ≤ (X s)^4 :=
  (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) b).trans p.square

lemma Fits.width_le (p : Fits s d b D B) : B ≤ (X s)^4 :=
  (Nat.le_mul_of_pos_left _ (one_le_pow₀ p.base)).trans p.room

lemma Fits.degree_le (p : Fits s d b D B) : D ≤ (X s)^4 := p.width.trans p.width_le

lemma Fits.dim_le (p : Fits s d b D B) : d ≤ (X s)^4 := p.degree.trans p.degree_le

lemma Fits.product (p : Fits s d b D B) : d*b^2 ≤ (X s)^4 := by
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul_left _ (p.degree.trans p.width)).trans p.room

lemma Fits.mult (p : Fits s d b D B) : 16*s*d ≤ X s ^ 6 := by
  have hx : 16 ≤ X s := le_trans (by decide) (X_min p.large)
  calc
    _ ≤ X s * X s * (X s)^4 := Nat.mul_le_mul (Nat.mul_le_mul hx (X_ge s)) p.dim_le
    _ = _ := by ring

lemma Fits.letters (p : Fits s d b D B) : 256*b^2*s ≤ X s ^ 6 := by
  have hx : 256 ≤ X s := le_trans (by decide) (X_min p.large)
  calc
    _ ≤ X s * (X s)^4 * X s := Nat.mul_le_mul (Nat.mul_le_mul hx p.square) (X_ge s)
    _ = _ := by ring

lemma Fits.box (p : Fits s d b D B) :
    2*(16*d*X s*B)+1 < (X s)^16 := by
  have hx := X_min p.large
  have h₁ : 1 ≤ 16*d*X s*B := by
    have := p.deg.trans p.width
    have hd := p.dim
    exact Nat.succ_le_of_lt (by positivity)
  calc
    _ ≤ 64*d*X s*B := by linarith only [h₁]
    _ ≤ X s * X s ^ 4 * X s * X s ^ 4 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) p.dim_le) le_rfl) p.width_le
    _ = (X s)^10 := by ring
    _ < _ := Nat.pow_lt_pow_right (by omega) (by decide)

lemma Fits.bcap (p : Fits s d b D B) :
    (2*(16*s*d*1*B)+1)^d < (1+1)^(16*s*d) := by
  have hk : 16*s*d*1 ≤ 16*d*X s := by
    rw [mul_one,mul_right_comm]
    exact Nat.mul_le_mul_left _ (X_ge s)
  rw [pow_mul,show 1+1=2 by decide,pow_X]
  exact Nat.pow_lt_pow_left (lt_of_le_of_lt
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hk)) _) p.box)
    (show 0 < d from p.dim).ne'

lemma Fits.scap (p : Fits s d b D B) :
    (2*(16*d*X s*B)+1)^d < (X s+1)^(16*d) := by
  rw [pow_mul]
  exact Nat.pow_lt_pow_left (p.box.trans_le (Nat.pow_le_pow_left (by omega) 16)) (show 0 < d from p.dim).ne'

end Scale

end
end TwoPrimeWindows.Returns
