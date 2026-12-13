module
public import TwoPrimeWindows.CostPeriod

/-!
# The estimate for one interval

Choose a safety factor h. A short list has relative packing loss
at most 1/h. A long list already pays for the entire interval when
the next end is within the permitted growth bound.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Cost

open Finset
open scoped Classical

variable {Q : Set ℕ} {s c A p X h r : ℕ} {a : ℤ}

lemma long_list (hs : 0 < s) (hg : X^(h*c) ≤ s^A) (hl : A < h*c*r) :
    X ≤ s^r := by
  have he := hg.trans (Nat.pow_le_pow_right hs hl.le)
  rw [Nat.mul_comm (h*c),pow_mul s] at he
  have hh : h*c ≠ 0 := by intro hz; rw [hz,zero_mul] at hl; omega
  exact (Nat.pow_le_pow_iff_left hh).mp he

lemma Base.to_next (ha : Base s Q a A A) (hs : 3 ≤ s) (hA : 2 ≤ A)
    (hp : Cut Q p) (hd : A ∣ p) (hl : A < p)
    (hh : 2 ≤ h) (hg : p^(h*(s*a.natAbs)) ≤ s^A) :
    (h-1)*s*p ≤ h*(s-1)*A*s^(late Q A p).card := by
  have hs' : 2 ≤ s := by omega
  rcases le_or_gt (h*(s*a.natAbs)*(late Q A p).card) A with hr|hr
  · let T := (late Q A p).erase p
    have he : T.card + 1 = (late Q A p).card :=
      card_erase_add_one (mem_late.mpr ⟨hp.1,hl,le_rfl⟩)
    have ht (q : ℕ) (hq : q ∈ T) : A < q := (mem_late.mp (mem_erase.mp hq).2).2.1
    obtain ⟨B,hB,hb,hc⟩ := local_selection hs' ha.pos ha.reserve hh ht
      ((Nat.mul_le_mul_left _ (show T.card ≤ (late Q A p).card by omega)).trans hr)
      (period A p)
    have hx := hb.trans (Nat.mul_le_mul_left _ (ha.local_pack hs' hp hd hl hB hc))
    rw [← he,pow_succ]
    calc
      _ = s*A*((h-1)*(period A p).card) := by
        conv_lhs => rw [← period_size ha.pos hd]
        ring
      _ ≤ s*A*(h*s^T.card*(s-1)) := Nat.mul_le_mul_left _ hx
      _ = _ := by ring
  · have hle := long_list (by omega : 0 < s) hg hr
    have hsA : s ≤ (s-1)*A := by
      have := Nat.mul_le_mul_left (s-1) hA
      omega
    exact Nat.mul_le_mul (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul (by omega) hsA) hle

lemma Base.to_inside (ha : Base s Q a A A) (hs : 3 ≤ s)
    (hh : 2 ≤ h) (hg : X^(h*(s*a.natAbs)) ≤ s^A) :
    X ≤ 4*s*A*s^(late Q A X).card := by
  have hs' : 0 < s := by omega
  have hpa := ha.pos
  rcases lt_or_ge X (2*A) with hx|hx
  · have hle := Nat.mul_le_mul_right A (show 2 ≤ 4*s by omega)
    exact hx.le.trans (hle.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hs')))
  rcases le_or_gt (h*(s*a.natAbs)*(late Q A X).card) A with hr|hr
  · have ht (q : ℕ) (hq : q ∈ late Q A X) : A < q := (mem_late.mp hq).2.1
    obtain ⟨B,hB,hb,hc⟩ := local_selection (show 2 ≤ s by omega) hpa ha.reserve
      (le_refl 2) ht ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh)).trans hr)
      (shifts s A X)
    have hl := hb.trans (Nat.mul_le_mul_left _ (ha.at_most_one (by omega) hx hB hc))
    rw [shifts_size hpa,show (2:ℕ)-1=1 by decide,one_mul,mul_one] at hl
    have hz := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2*s*A)).mp hl
    exact hz.le.trans (le_of_eq (by ring))
  · exact (long_list hs' hg hr).trans (Nat.le_mul_of_pos_left _ (by positivity))

end LocalTransfer.Dyadic.Profile.Cost
