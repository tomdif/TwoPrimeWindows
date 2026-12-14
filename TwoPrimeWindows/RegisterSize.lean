module
public import TwoPrimeWindows.RegisterTorsion
public import TwoPrimeWindows.RegisterDigits

/-!
# Evaluating the two torsion counts on a product of clocks
-/
@[expose] public section
noncomputable section
namespace LocalTransfer.Dyadic.Profile.Registers

open Finset
open scoped Classical

variable {ι : Type*} {n d m : ℕ} [NeZero n]

theorem torsion_multiple (he : n = d*m) (hd : 0 < d) (hm : 0 < m) :
    torsion d (ZMod n) = d := by
  have hh (x : ZMod n) : d • x = 0 ↔ m ∣ x.val := by
    calc
      d • x = 0 ↔ (↑(d * x.val) : ZMod n) = 0 := by
        rw [Nat.cast_mul,ZMod.natCast_zmod_val,nsmul_eq_mul]
      _ ↔ _ := by
        rw [ZMod.natCast_eq_zero_iff]
        generalize x.val = b
        rw [he,Nat.mul_dvd_mul_iff_left hd]
  have hl (j : Fin d) : j.val * m < n := by
    rw [he]
    exact Nat.mul_lt_mul_of_pos_right j.isLt hm
  let F : Fin d → {x : ZMod n // d • x = 0} := fun j =>
    ⟨↑(j.val*m),(hh _).mpr (by rw [ZMod.val_natCast_of_lt (hl j)]; exact dvd_mul_left ..)⟩
  let B : {x : ZMod n // d • x = 0} → Fin d := fun x =>
    ⟨x.val.val / m,(Nat.div_lt_iff_lt_mul hm).mpr (he ▸ ZMod.val_lt x.val)⟩
  have ha : Function.LeftInverse B F := by
    intro j
    apply Fin.ext
    change ((↑(j.val*m) : ZMod n).val / m) = j.val
    rw [ZMod.val_natCast_of_lt (hl j),Nat.mul_div_cancel _ hm]
  have hb : Function.RightInverse B F := by
    intro x
    apply Subtype.ext
    change (↑(x.val.val/m*m) : ZMod n) = x.val
    rw [Nat.div_mul_cancel ((hh _).mp x.property), ZMod.natCast_zmod_val]
  exact (Nat.card_congr (Equiv.mk F B ha hb).symm).trans (Nat.card_fin _)

theorem torsion_pi [Fintype ι] (G : ι → Type*) [∀ i, AddCommGroup (G i)] (a : ℕ) :
    torsion a (∀ i, G i) = ∏ i, torsion a (G i) := by
  unfold torsion
  rw [← Nat.card_pi]
  refine Nat.card_congr ⟨fun x i => ⟨x.val i,congrFun x.property i⟩,
    fun y => ⟨fun i => (y i).val, funext fun i => (y i).property⟩,
    fun _ => rfl,fun _ => rfl⟩

variable {p : ℕ} [NeZero p]

theorem torsion_first [Fintype ι] (p : ℕ) [NeZero p] (e : ι → ℕ) :
    torsion p (Times p e) = p^(Fintype.card ι) := by
  rw [torsion_pi]
  exact (prod_congr rfl fun i _ =>
    torsion_multiple (pow_succ' p (e i)) (NeZero.pos p) (pow_pos (NeZero.pos p) _)).trans
      (by simp)

private lemma square_one (p a : ℕ) [NeZero p] :
    torsion (p^2) (ZMod (p^(a+1))) = p * (if 0 < a then p else 1) := by
  rcases a with _|b
  · simp only [lt_self_iff_false,↓reduceIte,mul_one]
    have h (x : ZMod p) : p^2 • x = 0 := by
      rw [nsmul_eq_mul,Nat.cast_pow,ZMod.natCast_self,zero_pow (by decide : 2 ≠ 0),zero_mul]
    rw [show p^(0+1) = p from pow_one p]
    refine (Nat.card_congr (α := {x : ZMod p // p^2 • x = 0}) (β := ZMod p)
      ⟨Subtype.val,fun x => ⟨x,h x⟩,fun _ => rfl,fun _ => rfl⟩).trans (Nat.card_zmod p)
  · rw [ite_eq_left (Nat.succ_pos _),← sq]
    exact torsion_multiple (m := p^b)
      (by rw [← pow_add,show 2+b = b+1+1 by omega])
      (pow_pos (NeZero.pos p) _) (pow_pos (NeZero.pos p) _)

theorem torsion_second [Fintype ι] (p : ℕ) [NeZero p] (e : ι → ℕ) :
    torsion (p^2) (Times p e) = p^(Fintype.card ι + Fintype.card (High e)) := by
  rw [torsion_pi]
  simp_rw [square_one]
  rw [prod_mul_distrib,prod_ite]
  simp [pow_add,High,Fintype.card_subtype]

end LocalTransfer.Dyadic.Profile.Registers
