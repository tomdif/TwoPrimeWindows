module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring

/-!
# The first two digits of each cyclic clock

An exponent is written as e i + 1. The high position is used just
when e i is positive, even if the clock has further digits.
-/
@[expose] public section
noncomputable section
namespace LocalTransfer.Dyadic.Profile.Registers

open Finset
open scoped Classical

variable {ι : Type*} {p n : ℕ} [NeZero p]

abbrev Times (p : ℕ) (e : ι → ℕ) := ∀ i, ZMod (p^(e i+1))
abbrev High (e : ι → ℕ) := {i // 0 < e i}
abbrev Places (e : ι → ℕ) := ι ⊕ High e

def low (x : ZMod (p^(n+1))) : ZMod p := x.val
def high (x : ZMod (p^(n+1))) : ZMod p := (x.val / p : ℕ)

private lemma reduce_cast (a : ℕ) (h : 0 < n) : ((a % p^n : ℕ) : ZMod p) = a := by
  apply ZMod.val_injective
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_mod_of_dvd _ (dvd_pow_self _ h.ne')]

lemma low_add (x y : ZMod (p^(n+1))) :
    low (x+y) = low x + low y := by
  unfold low
  rw [ZMod.val_add,reduce_cast _ (Nat.succ_pos _),Nat.cast_add]

lemma low_pair (a b : ZMod p) (n : ℕ) :
    low (n:=n) ((↑(a.val+p*b.val) : ZMod (p^(n+1)))) = a := by
  rw [low,ZMod.val_natCast,reduce_cast _ (Nat.succ_pos _),
    Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero,ZMod.natCast_zmod_val]

private lemma high_reduce (a : ℕ) (h : 0 < n) :
    ((a % p^(n+1) / p : ℕ) : ZMod p) = ((a / p : ℕ) : ZMod p) := by
  rw [pow_succ',Nat.mod_mul_right_div_self,reduce_cast _ h]

lemma high_pair (a b : ZMod p) (h : 0 < n) :
    high (n:=n) ((↑(a.val+p*b.val) : ZMod (p^(n+1)))) = b := by
  rw [high,ZMod.val_natCast,high_reduce _ h,Nat.add_mul_div_left _ _ (NeZero.pos p),
    Nat.div_eq_of_lt (ZMod.val_lt a),zero_add,ZMod.natCast_zmod_val]

lemma high_add (x y : ZMod (p^(n+1))) (h : 0 < n) :
    high (x+y) = high x + (↑(((low x).val+y.val)/p) : ZMod p) := by
  have he : x.val+y.val = x.val%p+y.val+p*(x.val/p) := by
    rw [add_right_comm,Nat.mod_add_div]
  unfold high low
  rw [ZMod.val_add,high_reduce _ h,he,
    Nat.add_mul_div_left _ _ (NeZero.pos p),Nat.cast_add,ZMod.val_natCast,add_comm]

def read (p : ℕ) (e : ι → ℕ) : Places e → Times p e → ZMod p
  | .inl i, x => low (x i)
  | .inr j, x => high (x j.val)

theorem onto (e : ι → ℕ) : Function.Surjective (fun x i => read p e i x) := by
  intro v
  let w := fun i => if h : 0 < e i then v (.inr ⟨i,h⟩) else 0
  let x : Times p e := fun i => ↑((v (.inl i)).val+p*(w i).val)
  refine ⟨x,?_⟩
  funext i
  rcases i with i|j
  · exact low_pair (v (.inl i)) (w i) (e i)
  · change high (x j.val) = _
    exact (high_pair (v (.inl j.val)) (w j.val) j.property).trans
      (by simp [w,j.property])

end LocalTransfer.Dyadic.Profile.Registers
