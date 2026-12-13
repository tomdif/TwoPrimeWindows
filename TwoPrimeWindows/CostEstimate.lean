module
public import TwoPrimeWindows.CostSelection
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp

/-!
# The finite estimate with a prescribed number of strict savings

All error sums are rational. No infinite product or limit argument is used.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Cost

open Finset

variable {Q : Set ℕ} {s c p q k X Y L M : ℕ} {a : ℤ}
  {P T : Finset ℕ} {A B : Finset ℤ}

def loss (c : ℕ) (T : Finset ℕ) : ℚ := ∑ q ∈ T, (c:ℚ)/q

lemma loss_nonneg : 0 ≤ loss c T := sum_nonneg fun _ _ => by positivity

lemma loss_mono (h : P ⊆ T) : loss c P ≤ loss c T :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

private lemma ratio (hs : 2 ≤ s) (hq : c < q) (A : Finset ℤ) :
    ∃ B ⊆ A, (A.card:ℚ)*(1-(c:ℚ)/q) ≤ s*B.card ∧ Close s c q B := by
  obtain ⟨B,hb,he,hc⟩ := arc_packing hs (Nat.zero_lt_of_lt hq) hq.le A
  refine ⟨B,hb,?_,hc⟩
  have h : A.card*(q-c) ≤ s*B.card*q := by
    rw [Nat.mul_right_comm s]
    exact (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans he
  have h' : (A.card:ℚ)*(q-c:ℕ) ≤ (s:ℚ)*B.card*q := by exact_mod_cast h
  rw [Nat.cast_sub hq.le] at h'
  have hp : (0:ℚ) < q := by exact_mod_cast Nat.zero_lt_of_lt hq
  field_simp
  linarith

/-- Averaging over the ordinary coordinates, with an additive upper
bound for the relative loss. -/
theorem ordinary_selection (hs : 2 ≤ s) (ht : ∀ q ∈ T, c < q) (A : Finset ℤ) :
    ∃ B ⊆ A, (A.card:ℚ)*(1-loss c T) ≤ (s:ℚ)^T.card*B.card ∧
      ∀ q ∈ T, Close s c q B := by
  induction T using Finset.induction_on with
  | empty => exact ⟨A,Subset.rfl,by simp [loss],by simp⟩
  | @insert q T hn ih =>
    have hq := ht q (mem_insert_self ..)
    obtain ⟨B,hB,hb,hbc⟩ := ih (fun x hx => ht x (mem_insert_of_mem hx))
    obtain ⟨C,hC,hc,hcc⟩ := ratio hs hq B
    refine ⟨C,hC.trans hB,?_,?_⟩
    · have hh : (0:ℚ) < q := by exact_mod_cast Nat.zero_lt_of_lt hq
      have ht' : 0 ≤ 1-(c:ℚ)/q := sub_nonneg.mpr ((div_le_one hh).mpr (by exact_mod_cast hq.le))
      have add : loss c (insert q T) = (c:ℚ)/q+loss c T := sum_insert hn
      rw [add, card_insert_of_notMem hn,pow_succ,mul_assoc]
      calc
        _ ≤ A.card*(1-loss c T)*(1-(c:ℚ)/q) := by
          have hne : 0 ≤ (A.card:ℚ)*loss c T*((c:ℚ)/q) :=
            mul_nonneg (mul_nonneg (by positivity) loss_nonneg) (by positivity)
          linarith
        _ ≤ (s:ℚ)^T.card * B.card*(1-(c:ℚ)/q) := mul_le_mul_of_nonneg_right hb ht'
        _ = (s:ℚ)^T.card * (B.card*(1-(c:ℚ)/q)) := mul_assoc ..
        _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)
    · intro p hp
      rcases mem_insert.mp hp with rfl|h
      · exact hcc
      · exact (hbc p h).subset hC

/-- A common last step for the summable and general estimates. -/
theorem Savings.finish (h : Savings s Q a M Y L P)
    (hs : 2 ≤ s) (ha : Base s Q a M Y) (hl : L ≤ X) (hx : 2*Y ≤ X)
    (D : ℕ) (hb : B ⊆ shifts s M X)
    (he : (shifts s M X).card ≤ D*s^(late Q Y X \ P).card*B.card)
    (hbc : ∀ q ∈ late Q Y X \ P, Close s (s*a.natAbs) q B) :
    X*s^P.card < 2*s*M*D*(s-1)^P.card * s^count Q X := by
  let T := late Q Y X \ P
  let A := shifts s M X
  obtain ⟨C,hC,hc,hcc⟩ := h.2 X hl B
    (fun x he => shifts_multiples _ (hb he)) hbc
  have hle : C.card ≤ 1 := ha.at_most_one hs hx (hC.trans hb) hcc
  have hbl : B.card ≤ (s-1)^P.card := by
    simpa using hc.trans (Nat.mul_le_mul_left _ hle)
  have hA : A.card ≤ D*s^T.card*(s-1)^P.card :=
    he.trans (Nat.mul_le_mul_left _ hbl)
  have hcard : T.card + P.card ≤ count Q X := by
    have hsub : P ⊆ late Q Y X := h.1.trans (late_mono hl)
    unfold T count
    rw [card_sdiff_add_card_eq_card hsub]
    exact card_le_card sdiff_subset
  have hm := ha.pos
  have hs' : 0 < s := by omega
  have hX : X < 2*s*M*A.card := by
    unfold A
    rw [shifts_size hm,Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  calc
    _ < 2*s*M*A.card*s^P.card := Nat.mul_lt_mul_of_pos_right hX (by positivity)
    _ ≤ 2*s*M*(D*s^T.card*(s-1)^P.card)*s^P.card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hA)
    _ = 2*s*M*D*(s-1)^P.card * s^(T.card+P.card) := by rw [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs' hcard)

/-- Integer form of the estimate when the loss is at most one half. -/
theorem Savings.estimate (h : Savings s Q a M Y L P)
    (hs : 2 ≤ s) (ha : Base s Q a M Y) (hl : L ≤ X) (hx : 2*Y ≤ X)
    (ht : loss (s*a.natAbs) (late Q Y X) ≤ 1/2) :
    X*s^P.card < 4*s*M*(s-1)^P.card * s^count Q X := by
  let T := late Q Y X \ P
  let A := shifts s M X
  have hT : T ⊆ late Q Y X := sdiff_subset
  have hq (q : ℕ) (hq : q ∈ T) : s*a.natAbs < q :=
    ha.reserve.trans_lt (mem_late.mp (hT hq)).2.1
  obtain ⟨B,hB,hb,hbc⟩ := ordinary_selection hs hq A
  have he := (loss_mono hT).trans ht
  have h₁ : (A.card:ℚ)*(1/2) ≤ (A.card:ℚ)*(1-loss (s*a.natAbs) T) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h₂ : (A.card:ℚ) ≤ 2*(s:ℚ)^T.card * B.card := by linarith [h₁.trans hb]
  have hA : A.card ≤ 2*s^T.card * B.card := by exact_mod_cast h₂
  rw [show 4*s*M=2*s*M*2 by ring]
  exact h.finish hs ha hl hx 2 hB hA hbc

end LocalTransfer.Dyadic.Profile.Cost
