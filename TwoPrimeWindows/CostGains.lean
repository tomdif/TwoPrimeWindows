module
public import TwoPrimeWindows.CostPartial
public import TwoPrimeWindows.CostSubpower

/-!
# Multiplying the savings from partial recovery

Each selected interval gets its own integer K. Its contribution to
the ratio U/V is sK/(sK-1). No common precision is required.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Cost

open Finset
open scoped Classical

inductive Gains (s : ℕ) (Q : Set ℕ) (a : ℤ) (M : ℕ) : ℕ → ℕ → ℕ → Prop where
  | start (X : ℕ) : Gains s Q a M X 1 1
  | step {L p X U V K : ℕ} : Gains s Q a M L U V → p ∈ Q → L < p → p ≤ X →
      0 < K → Captures s K Q a M p X →
      Gains s Q a M X (U*(s*K)) (V*(s*K-1))

/-- At cost s per coordinate, using P for the strict savings, a ratio
of U/V is retained up to the constant s^Y paid at the start. -/
def Retains (s : ℕ) (Q : Set ℕ) (a : ℤ) (W Y L U V : ℕ) (P : Finset ℕ) : Prop :=
  P ⊆ late Q Y L ∧ ∀ X ≥ L, ∀ A : Finset ℤ, Multiples W A →
    (∀ q ∈ late Q Y X \ P, Close s (s*a.natAbs) q A) →
      ∃ B ⊆ A, U*A.card ≤ s^Y*V*s^P.card*B.card ∧
        ∀ q ∈ late Q Y X, Close s (s*a.natAbs) q B

variable {s p M W L Y X U V K : ℕ} {Q : Set ℕ} {a : ℤ} {P : Finset ℕ}

lemma Gains.extend {Z : ℕ} (h : Gains s Q a M X U V) (hz : X ≤ Z) :
    Gains s Q a M Z U V := by
  cases h with
  | start => exact .start _
  | step g hp hl hu hk he =>
    exact g.step hp hl (hu.trans hz) hk (he.mono (dvd_refl _) hz)

private lemma price_step (hs : 2 ≤ s) (hu : U ≤ s^L*V)
    (hl : L < Y) (hk : 0 < K) :
    U*(s*K) ≤ s^Y*(V*(s*K-1)) := by
  have hi : K ≤ s*K-1 := by
    have := Nat.mul_le_mul_right K hs
    omega
  calc
    _ ≤ s^L*V*(s*K) := Nat.mul_le_mul_right _ hu
    _ = s^(L+1)*(V*K) := by rw [pow_succ]; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hl)
      (Nat.mul_le_mul_left _ hi)

lemma Gains.bounded (h : Gains s Q a M X U V) (hs : 2 ≤ s) :
    U ≤ s^X * V := by
  induction h with
  | start => rw [mul_one]; exact Nat.pow_pos (by omega)
  | step _ _ hl hu hk _ ih => exact price_step hs ih (hl.trans_le hu) hk

lemma retains_empty (Q : Set ℕ) (a : ℤ) (W L : ℕ)
    (hb : U ≤ s^Y*V) : Retains s Q a W Y L U V ∅ := by
  refine ⟨empty_subset _,fun X _ A _ h => ⟨A,Subset.rfl,?_,by simpa using h⟩⟩
  simpa using Nat.mul_le_mul_right A.card hb

lemma Retains.step (h : Retains s Q a W Y L U V P)
    (hs : 2 ≤ s) (ha : Base s Q a W Y) (hp : p ∈ Q) (hy : Y < p)
    (hl : L < p) (hu : p ≤ X) (hr : Captures s K Q a W p X) :
    Retains s Q a W Y X (U*(s*K)) (V*(s*K-1)) (insert p P) := by
  have hn : p ∉ P := fun e => hl.not_ge (mem_late.mp (h.1 e)).2.2
  refine ⟨insert_subset (mem_late.mpr ⟨hp,hy,hu⟩)
    (h.1.trans (late_mono (by omega))),?_⟩
  intro Z hz A hm hc
  have hold : ∀ q ∈ late Q Y L \ P, Close s (s*a.natAbs) q A := by
    intro q hq
    obtain ⟨he,hnq⟩ := mem_sdiff.mp hq
    have hl' := (mem_late.mp he).2.2
    exact hc q (mem_sdiff.mpr ⟨late_mono (by omega) he,by simp [hnq,show q ≠ p by omega]⟩)
  obtain ⟨B,hB,hb,hbc⟩ := h.2 L le_rfl A hm hold
  have hall (q : ℕ) (hq : q ∈ late Q Y Z) (hne : q ≠ p) :
      Close s (s*a.natAbs) q B := by
    by_cases e : q ∈ P
    · exact hbc q (h.1 e)
    exact (hc q (mem_sdiff.mpr ⟨hq,by simp [e,hne]⟩)).subset hB
  obtain ⟨C,hC,hc',hc''⟩ := hr.select hs ha hy (B:=B)
    (fun b hb => hm b (hB hb))
    (fun q hq h₁ h₂ => hall q (mem_late.mpr ⟨hq,h₁,h₂.trans hz⟩))
  refine ⟨C,hC.trans hB,?_,?_⟩
  · rw [card_insert_of_notMem hn,pow_succ]
    calc
      _ = (s*K)*(U*A.card) := by ring
      _ ≤ (s*K)*(s^Y*V*s^P.card*B.card) := Nat.mul_le_mul_left _ hb
      _ = (s*s^Y*V*s^P.card)*(K*B.card) := by ring
      _ ≤ (s*s^Y*V*s^P.card)*((s*K-1)*C.card) := Nat.mul_le_mul_left _ hc'
      _ = _ := by ring
  · intro q hq
    by_cases e : q = p
    · exact e.symm ▸ hc''
    exact (hall q hq e).subset hC

theorem Gains.retains (h : Gains s Q a M X U V)
    (hs : 2 ≤ s) (ha : Base s Q a W Y) (hd : M ∣ W) :
    ∃ P, Retains s Q a W Y X U V P := by
  induction h with
  | start =>
    exact ⟨∅,retains_empty _ _ _ _ (by rw [mul_one]; exact Nat.pow_pos (by omega))⟩
  | @step L p X U V K h hp hl hu hk hr ih =>
    rcases le_or_gt p Y with hy|hy
    · exact ⟨∅,retains_empty _ _ _ _ (price_step hs (h.bounded hs) (hl.trans_le hy) hk)⟩
    obtain ⟨P,hP⟩ := ih
    exact ⟨_,hP.step hs ha hp hy hl hu (hr.mono hd le_rfl)⟩

end LocalTransfer.Dyadic.Profile.Cost
