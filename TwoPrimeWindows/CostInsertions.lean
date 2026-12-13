module
public import TwoPrimeWindows.CostExtra

/-!
# One insertion per squaring scale

At the i-th scale the extra modulus is divisible by i!. This
preserves divisibility by every fixed integer on the tail.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Cost

open Finset
open scoped Classical

namespace Insertions

def scale (B i : ℕ) := B^(2^i)
def factor (C i : ℕ) := C*i.factorial

variable {B C i X k : ℕ} {Q : Set ℕ} {f : ℕ → ℕ}

lemma grow (B i : ℕ) : scale B (i+1) = (scale B i)^2 := by
  unfold scale
  rw [pow_succ,pow_mul]

lemma scales (hb : 2 ≤ B) : StrictMono (scale B) := by
  intro i j h
  exact Nat.pow_lt_pow_right hb (Nat.pow_lt_pow_right (by decide) h)

lemma factor_min (hc : 2 ≤ C) (i : ℕ) : 2 ≤ factor C i :=
  hc.trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))

lemma extends_factor (hc : 2 ≤ C) (i : ℕ) : factor C (i+1) ≤ factor C i^2 := by
  have ht : i+1 ≤ factor C i := by
    cases i with
    | zero => exact (show 1 ≤ 2 by decide).trans (factor_min hc 0)
    | succ k =>
      have h := Nat.mul_le_mul_right (k+1) (factor_min hc k)
      rw [show factor C (k+1) = factor C k*(k+1) by
        unfold factor; rw [Nat.factorial_succ]; ring]
      omega
  rw [sq,show factor C (i+1) = factor C i*(i+1) by
    unfold factor; rw [Nat.factorial_succ]; ring]
  exact Nat.mul_le_mul_left _ ht

lemma fits (hc : 2 ≤ C) (hb : overhead*C^3 ≤ B) (i : ℕ) :
    overhead*factor C i^3 ≤ scale B i := by
  induction i with
  | zero => simpa [scale,factor] using hb
  | succ i ih =>
    rw [grow]
    apply le_trans _ (Nat.pow_le_pow_left ih _)
    rw [mul_pow,← pow_mul,show 3*2=2*3 by decide,pow_mul]
    exact Nat.mul_le_mul (Nat.le_self_pow (by decide) _)
      (Nat.pow_le_pow_left (extends_factor hc i) _)

structure Added (Q : Set ℕ) (C B : ℕ) (f : ℕ → ℕ) : Prop where
  start : 2 ≤ B
  step : ∀ i, Extra Q (factor C i) (scale B i) (f i)

theorem build (h : PowerCuts Q 2) (Z : ℕ) :
    ∃ C B f, Z ≤ B ∧ Added Q C B f := by
  obtain ⟨L,hL⟩ := h
  let C := max L 2
  let B := max (overhead*C^3) (max Z 2)
  have hc : 2 ≤ C := le_max_right ..
  have hb : overhead*C^3 ≤ B := le_max_left ..
  have he (i : ℕ) : ∃ q, Extra Q (factor C i) (scale B i) q := by
    apply choose_extra (factor_min hc i) (fits hc hb i)
    have hh : C ≤ factor C i := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
    exact fun X hx => hL X (((le_max_left ..).trans hh).trans hx)
  choose f hf using he
  exact ⟨C,B,f,(le_max_left ..).trans (le_max_right ..),
    (le_max_right ..).trans (le_max_right ..),hf⟩

lemma Added.height (h : Added Q C B f) (i : ℕ) :
    B < f i ∧ f i ≤ scale B (i+1) := by
  have hb : B ≤ scale B i := by
    simpa [scale] using (scales h.start).monotone (Nat.zero_le i)
  exact ⟨hb.trans_lt (h.step i).lower,by rw [grow]; exact (h.step i).upper⟩

def enlarged (Q : Set ℕ) (f : ℕ → ℕ) : Set ℕ := {q | q ∈ Q ∨ ∃ i, q = f i}

lemma subset (Q : Set ℕ) (f : ℕ → ℕ) : Q ⊆ enlarged Q f := fun _ h => .inl h

lemma Added.positive (h : Added Q C B f) (pos : ∀ q ∈ Q, 0 < q) :
    ∀ q ∈ enlarged Q f, 0 < q := by
  rintro q (he|⟨i,rfl⟩)
  · exact pos _ he
  exact Nat.zero_lt_of_lt (h.height i).1

theorem Added.no_cut (h : Added Q C B f) :
    ∀ p ≥ B^2, ¬ Cut (enlarged Q f) p := by
  intro p hp he
  rcases he.1 with ht|⟨i,rfl⟩
  · have hu : ∃ i, p < scale B (i+2) := by
      exact ⟨p,(show p < p+2 by omega).trans_le ((scales h.start).id_le _)⟩
    have hl : scale B (Nat.find hu+1) ≤ p := by
      cases eq : Nat.find hu with
      | zero => simpa [scale] using hp
      | succ i => exact le_of_not_gt (Nat.find_min hu (show i < Nat.find hu by omega))
    have hh : p ≤ scale B (Nat.find hu)^4 := by
      have hi := Nat.find_spec hu
      rw [grow,grow,← pow_mul] at hi
      exact hi.le
    exact (h.step _).blocks p ht hh
      (he.2 _ (.inr ⟨_,rfl⟩) ((h.height (Nat.find hu)).2.trans hl))
  obtain ⟨r,hr,hl,hn⟩ := (h.step i).earlier
  exact hn (he.2 _ (.inl hr) hl)

/-- If B is at least s then there are at most k extra tests through
any X below s raised to 2^k. -/
lemma Added.price {s : ℕ} (h : Added Q C B f) (hs : s ≤ B)
    (hx : X < s^(2^k)) :
    count (enlarged Q f) X ≤ count Q X + k := by
  have hu : through (enlarged Q f) X ⊆ through Q X ∪ (range k).image f := by
    intro q hq
    obtain ⟨ht,hq⟩ := mem_through.mp hq
    rcases ht with ht|⟨i,rfl⟩
    · exact mem_union_left _ (mem_through.mpr ⟨ht,hq⟩)
    refine mem_union_right _ (mem_image.mpr ⟨i,mem_range.mpr ?_,rfl⟩)
    by_contra! hn
    have hl : s^(2^k) ≤ scale B i :=
      (Nat.pow_le_pow_left hs _).trans ((scales h.start).monotone hn)
    exact (h.step i).lower.not_ge (hq.trans (hx.le.trans hl))
  apply (card_le_card hu).trans
  apply (card_union_le ..).trans
  exact Nat.add_le_add_left (card_image_le.trans (card_range k).le) _

end Insertions

end LocalTransfer.Dyadic.Profile.Cost
