module
public import TwoPrimeWindows.ResidueLimit
public import Mathlib.Tactic.Linarith

/-!
# A binary sequence can be hidden inside the rows below the sharp width
The jumps have size C B^k. The sign is chosen opposite to the current
representative. The two allowed positions differ by exactly one row.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Signals

def grid (j : ℕ) := (j+1)*(j+2)
def atRow (s : ℕ → Bool) (j : ℕ) := grid j + if s j then 1 else 0

variable (s : ℕ → Bool)
lemma grid_grow (j : ℕ) : grid j + (2*j+4) = grid (j+1) := by unfold grid; ring
lemma grid_le (j : ℕ) : j+2 ≤ grid j := Nat.le_mul_of_pos_left _ (by omega)
lemma band (j : ℕ) : grid j ≤ atRow s j ∧ atRow s j ≤ grid j + 1 := by
  unfold atRow
  split <;> omega
lemma jump_gap (j : ℕ) : atRow s j + (j+1) ≤ grid (j+1) := by
  have := band s j
  rw [← grid_grow]
  omega

variable (B C : ℕ)

def q (j : ℕ) := C*B^atRow s j

def a : ℕ → ℤ
  | 0 => 1
  | j+1 =>
    let b := a j
    if b < 0 then b + (q s B C j : ℤ) else b - (q s B C j : ℤ)

lemma jumps (j : ℕ) : (q s B C j:ℤ) ∣ a s B C (j+1) - a s B C j ∧
    (a s B C (j+1) - a s B C j).natAbs = q s B C j := by
  rw [a]
  split <;> simp

variable {B C} (hb : 3*C ≤ B) (hc : 0<C)
include hb hc

lemma hp : 2 ≤ B := by omega

lemma grow (j : ℕ) :
    3*q s B C j ≤ B^grid (j+1) := by
  have ht := jump_gap s j
  rw [q,← mul_assoc]
  exact (Nat.mul_le_mul_right _ hb).trans
    (by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by omega))

lemma small (j : ℕ) :
    0 < (a s B C j).natAbs ∧ 3*(a s B C j).natAbs < B^grid j := by
  induction j with
  | zero =>
    change 0 < 1 ∧ 3*1 < B^2
    have e : 3^2 ≤ B^2 := Nat.pow_le_pow_left (by omega) _
    omega
  | succ j ih =>
    have hq : B^grid j ≤ q s B C j :=
      (Nat.pow_le_pow_right (by omega) (band s j).1).trans (Nat.le_mul_of_pos_left _ hc)
    have hu := grow s hb hc j
    rw [a]
    split <;> omega

lemma short_after (j : ℕ) : (a s B C (j+1)).natAbs < q s B C j := by
  have h := small s hb hc j
  have hq : B^grid j ≤ q s B C j :=
    (Nat.pow_le_pow_right (by omega) (band s j).1).trans (Nat.le_mul_of_pos_left _ hc)
  rw [a]
  split <;> omega

lemma exists_lift :
    ∃ x : Profile, ∀ j, x.represents (q s B C j) (a s B C j) := by
  have hB : 0<B := by omega
  refine residue_chain (fun _ => by unfold q; positivity) (fun j => ?_) (fun j => (jumps s B C j).1)
  exact mul_dvd_mul (dvd_refl _) (pow_dvd_pow B (by
    have := jump_gap s j
    have := (band s (j+1)).1
    omega))

#print axioms exists_lift
end LocalTransfer.Dyadic.Profile.Signals
