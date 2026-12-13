module
public import TwoPrimeWindows.ReturnCost
public import Mathlib.Data.Nat.Log

/-!
# A nearly quadratic simultaneous return

At fixed expansion bound b and radius 1/r, a nonempty subset of
the first C(b,r) d² (1 + floor(log₁₆ d))⁴ positions suffices.
The constants are chosen for explicitness. All boxes are open.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

variable {b d r v : ℕ} {x : ℕ → Fin d → ℝ}

namespace Scale

def exponent (r : ℕ) := Nat.clog 2 (4*r)

def size (b r : ℕ) := b^2 * Trig.width r (exponent r + 6)

def offset (b r : ℕ) := max 12 (Nat.clog 16 (size b r)+1)

def index (b r d : ℕ) := offset b r + Nat.log 16 d

lemma X_four (s : ℕ) : X s ^ 4 = 16^s := by
  rw [← pow_X,pow_mul]
  rfl

lemma index_large (b r d : ℕ) : 12 ≤ index b r d :=
  (le_max_left ..).trans (Nat.le_add_right ..)

lemma index_room (b r d : ℕ) :
    b^2 * Trig.width r ((exponent r+6)*d) ≤ (X (index b r d))^4 := by
  rw [X_four,show b^2 * Trig.width r ((exponent r+6)*d) = size b r * d by
    unfold size Trig.width
    ring]
  have hu := Nat.le_pow_clog (by decide : 1 < 16) (size b r)
  have hd := Nat.lt_pow_succ_log_self (by decide : 1 < 16) d
  apply (Nat.mul_le_mul hu hd.le).trans
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold index offset
  omega

end Scale

/-- Constant depending only on the expansion bound and radius. -/
def returnConstant (b r : ℕ) :=
  10^14 * (16^Scale.offset b r)^2 * (Scale.offset b r)^4

/-- The dimension term uses an integer logarithm in base 16. -/
def returnLength (b r d : ℕ) :=
  returnConstant b r * d^2 * (Nat.log 16 d + 1)^4

lemma Scale.length_le (b r : ℕ) (hd : 1 ≤ d) :
    Scale.length (Scale.index b r d) ≤ returnLength b r d := by
  have h₁ : Scale.X (Scale.index b r d)^4 ≤ 16^Scale.offset b r * d := by
    rw [Scale.X_four,Scale.index,pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 16 (by omega))
  have h₂ : Scale.index b r d ≤ Scale.offset b r * (Nat.log 16 d + 1) := by
    have ht : Nat.log 16 d ≤ Scale.offset b r * Nat.log 16 d :=
      Nat.le_mul_of_pos_left _ (by unfold Scale.offset; omega)
    rw [Scale.index,mul_add,mul_one]
    omega
  rw [Scale.length,show 8 = (4:ℕ)*2 by decide,pow_mul]
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ 2))
    (Nat.pow_le_pow_left h₂ 4)).trans
  exact le_of_eq (by unfold returnLength returnConstant; ring)

/-- The simultaneous return theorem for any expanding orbit.
The coordinates at time zero are arbitrary real numbers. -/
theorem near_quadratic (hd : 1 ≤ d) (hr : 1 ≤ r) (o : Orbit x b) :
    ∃ A ⊆ range (returnLength b r d), A.Nonempty ∧
      ∀ i, circleDist (pointSum x A i) < 1/(r:ℝ) := by
  obtain ⟨A,hs,ha,hret⟩ := Scale.return_at_scale hd hr
    (Nat.le_pow_clog (by decide : 1 < 2) (4*r)) (Scale.index_large b r d) o
    (Scale.index_room b r d)
  exact ⟨A,hs.trans (range_mono (Scale.length_le _ _ hd)),ha,hret⟩

theorem Avoids.bound (h : Avoids x r (range v)) (hd : 1 ≤ d) (hr : 1 ≤ r)
    (o : Orbit x b) : v < returnConstant b r * d^2 * (Nat.log 16 d + 1)^4 := by
  by_contra! hh
  obtain ⟨A,hs,ha,hret⟩ := near_quadratic hd hr o
  obtain ⟨i,hi⟩ := h A (hs.trans (range_mono hh)) ha
  exact hi.not_gt (hret i)

/-- A mixed radix form where the weights of the digits are integers.
Only the quotients between successive weights are restricted. -/
theorem mixed_digits (hd : 1 ≤ d) (hr : 1 ≤ r) (y : Fin d → ℝ)
    (a : ℕ → ℕ) (ha : ∀ j, 2 ≤ a j) (hb : ∀ j, a j ≤ b) :
    ∃ A ⊆ range (returnLength b r d), A.Nonempty ∧
      ∀ i, circleDist (↑(∑ j ∈ A, ∏ l ∈ range j, a l) * y i) < 1/(r:ℝ) := by
  let x : ℕ → Fin d → ℝ := fun j i => ↑(∏ l ∈ range j, a l) * y i
  have o : Orbit x b := by
    refine ⟨a,ha,hb,?_⟩
    intro j i
    simp only [x,prod_range_succ,Nat.cast_mul]
    ring
  obtain ⟨A,hs,hn,hh⟩ := near_quadratic hd hr o
  refine ⟨A,hs,hn,fun i => ?_⟩
  rw [Nat.cast_sum,sum_mul]
  exact hh i

/-- The restricted digits 0 and 1 suffice, with one set of positions
working for all the real coordinates. -/
theorem binary_digits (hd : 1 ≤ d) (hr : 1 ≤ r) (hb : 2 ≤ b) (y : Fin d → ℝ) :
    ∃ A ⊆ range (returnLength b r d), A.Nonempty ∧
      ∀ i, circleDist (↑(∑ j ∈ A, b^j) * y i) < 1/(r:ℝ) := by
  simpa only [prod_const,card_range] using mixed_digits hd hr y (fun _ => b)
    (fun _ => hb) (fun _ => le_rfl)

/-- Any set of coordinates detecting every nonzero binary word must
satisfy the lower bound, even for closed target intervals. -/
theorem detector_bound (hd : 1 ≤ d) (hr : 1 ≤ r) (hb : 2 ≤ b) (y : Fin d → ℝ)
    (hit : ∀ A ⊆ range v, A.Nonempty →
      ∃ i, 1/(r:ℝ) ≤ circleDist (↑(∑ j ∈ A, b^j) * y i)) :
    v < returnConstant b r * d^2 * (Nat.log 16 d + 1)^4 := by
  by_contra! hh
  obtain ⟨A,hs,hn,hret⟩ := binary_digits hd hr hb y
  obtain ⟨i,hi⟩ := hit A (hs.trans (range_mono hh)) hn
  exact hi.not_gt (hret i)

end
end TwoPrimeWindows.Returns
