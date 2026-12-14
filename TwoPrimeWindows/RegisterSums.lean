module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Overlap of translated integer rows on a finite additive group
-/
@[expose] public section
noncomputable section
namespace LocalTransfer.Dyadic.Profile.Registers

open Finset
open scoped Classical

variable {G : Type*} [AddCommGroup G] [Fintype G]
  {ι : Type*} {S : Finset ι} {w : ι → G → ℤ}

def corrInt (S : Finset ι) (w : ι → G → ℤ) (a : ι → G) : ℤ :=
  ∑ x, ∏ i ∈ S, w i (x+a i)

def Stable (S : Finset ι) (w : ι → G → ℤ) : Prop :=
  ∀ a b, corrInt S w a = corrInt S w b

/-- If one family is invariant, average over the shift of a single row. -/
theorem Stable.erase (hs : Stable S w) {i : ι} (hi : i ∈ S) (a : ι → G) :
    (Fintype.card G : ℤ) * corrInt S w a =
      (∑ y, w i y) * corrInt (S.erase i) w a := by
  have ht : (Fintype.card G : ℤ) * corrInt S w a =
      ∑ y, corrInt S w (Function.update a i y) := by
    simpa using sum_congr (rfl : (univ : Finset G) = univ)
      (fun y _ => hs a (Function.update a i y))
  rw [ht]
  unfold corrInt
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro x _
  have hh (y : G) :
      (∏ j ∈ S, w j (x + Function.update a i y j)) =
        w i (x + y) * ∏ j ∈ S.erase i, w j (x+a j) := by
    rw [← mul_prod_erase S _ hi,Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  simp_rw [hh]
  rw [← sum_mul]
  have hh' : (∑ y, w i (x+y)) = ∑ y, w i y :=
    Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl
  rw [hh']

end LocalTransfer.Dyadic.Profile.Registers
