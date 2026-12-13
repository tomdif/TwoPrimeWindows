module
public import TwoPrimeWindows.ArcCycle
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting turns of the circle

On any cycle of jumps, every position is passed equally often.
We count points with their multiplicities, using half-open jumps.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Cost

open Finset
open scoped Classical

namespace Arc

def turns (C : Finset ℕ) (f : ℕ → ℕ) := ∑ x ∈ C, wrap x (f x)

variable {s p x t K : ℕ} {E C : Finset ℕ} {f : ℕ → ℕ} {α : Type*}
    {A : Finset α} {v : α → ℕ}

lemma Cycle.inside (h : Cycle s p E C f) (hx : x ∈ C) : x < p :=
  h.grid x (h.sub hx)

lemma Cycle.positive (h : Cycle s p E C f) : 0 < p := by
  obtain ⟨x,hx⟩ := h.nonempty
  exact Nat.zero_lt_of_lt (h.inside hx)

lemma Cycle.sum_perm (h : Cycle s p E C f) (g : ℕ → ℕ) :
    ∑ x ∈ C, g (f x) = ∑ x ∈ C, g x := by
  have he := sum_image (f:=g) h.inj
  rwa [h.permutes,eq_comm] at he

theorem Cycle.length (h : Cycle s p E C f) :
    ∑ x ∈ C, step p x (f x) = p*turns C f := by
  have he := sum_congr (s₁:=C) rfl (fun x hx => step_sum (y:=f x) (h.inside hx))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,h.sum_perm (fun z => z)] at he
  unfold turns
  omega

theorem Cycle.strict (h : Cycle s p E C f) : C.card < s*turns C f := by
  have he := sum_lt_sum_of_nonempty h.nonempty h.long
  rw [sum_const,smul_eq_mul,← mul_sum,h.length] at he
  apply Nat.lt_of_mul_lt_mul_right (a:=p)
  exact he.trans_eq (by ring)

lemma Cycle.turns_pos (h : Cycle s p E C f) : 0 < turns C f := by
  by_contra! hn
  have ih := h.strict
  rw [show turns C f = 0 by omega, mul_zero] at ih
  omega

lemma Cycle.passes (h : Cycle s p E C f) (ht : t < p) :
    ∑ x ∈ C, (if dist p x t < step p x (f x) then 1 else 0) = turns C f := by
  have he := sum_congr (s₁:=C) rfl (fun x hx =>
    indicator (h.inside hx) ht (h.inside (h.has hx)))
  have hh := h.sum_perm (fun x => if t < x then 1 else 0)
  rw [sum_add_distrib,sum_add_distrib,hh] at he
  unfold turns
  omega

def across (p x y : ℕ) (A : Finset α) (v : α → ℕ) :=
  A.filter fun a => dist p x (v a) < step p x y

lemma Cycle.mass (h : Cycle s p E C f) (hv : ∀ a ∈ A, v a < p) :
    ∑ x ∈ C, (across p x (f x) A v).card = turns C f*A.card := by
  calc
    _ = ∑ x ∈ C, ∑ a ∈ A, (if dist p x (v a) < step p x (f x) then 1 else 0) := by
      apply sum_congr rfl
      intro x hx
      simp [across]
    _ = ∑ _a ∈ A, turns C f := by
      rw [sum_comm]
      exact sum_congr rfl (fun a ha => h.passes (hv a ha))
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]

lemma Cycle.some_heavy (h : Cycle s p E C f) (hv : ∀ a ∈ A, v a < p) :
    ∃ x ∈ C, turns C f*A.card ≤ C.card*(across p x (f x) A v).card := by
  obtain ⟨x,hx,hh⟩ := C.exists_max_image (fun z => (across p z (f z) A v).card) h.nonempty
  refine ⟨x,hx,?_⟩
  rw [← h.mass hv]
  exact sum_le_card_nsmul _ _ _ hh

theorem Cycle.heavy (h : Cycle s p E C f) (hv : ∀ a ∈ A, v a < p)
    (hk : turns C f ≤ K) :
    ∃ x ∈ C, K*A.card ≤ (s*K-1)*(across p x (f x) A v).card := by
  obtain ⟨x,hx,hh⟩ := h.some_heavy hv
  have hr : K*C.card + turns C f ≤ turns C f*(s*K) := by
    calc
      _ ≤ K*(C.card+1) := by rw [mul_add,mul_one]; omega
      _ ≤ K*(s*turns C f) := Nat.mul_le_mul_left _ h.strict
      _ = _ := by ring
  have hc : K*C.card ≤ turns C f*(s*K-1) := by rw [Nat.mul_sub,mul_one]; omega
  refine ⟨x,hx,?_⟩
  apply Nat.le_of_mul_le_mul_left _ h.turns_pos
  calc
    _ = K*(turns C f*A.card) := by ring
    _ ≤ K*(C.card*(across p x (f x) A v).card) := Nat.mul_le_mul_left _ hh
    _ ≤ _ := by rw [← mul_assoc,← mul_assoc]; exact Nat.mul_le_mul_right _ hc

end Arc

end LocalTransfer.Dyadic.Profile.Cost
