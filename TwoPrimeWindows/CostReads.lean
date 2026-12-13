module
public import TwoPrimeWindows.CostCuts

/-!
# Counting intervals that recover a residue

Fix an integer a and an initial congruence modulo M. A prefix
recovers p if missing it while in that congruence class forces
agreement with a modulo p. Each disjoint interval recovering a
test from within that interval can be used for one strict saving.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Cost

open Finset
open scoped Classical

def Recovers (s : ℕ) (Q : Set ℕ) (a : ℤ) (M p X : ℕ) : Prop :=
  ∀ b : ℤ, (M:ℤ) ∣ b-a → (∀ q ∈ Q, q ≤ X → Small s 0 q b) → (p:ℤ) ∣ b-a

/-- At least k disjoint recovery intervals ending by X. -/
inductive Reads (s : ℕ) (Q : Set ℕ) (a : ℤ) (M : ℕ) : ℕ → ℕ → Prop where
  | zero (X : ℕ) : Reads s Q a M X 0
  | step {L p X k : ℕ} : Reads s Q a M L k → p ∈ Q → L < p → p ≤ X →
      Recovers s Q a M p X → Reads s Q a M X (k+1)

variable {Q : Set ℕ} {s p M W k j L X Y Z : ℕ} {a : ℤ}

lemma Recovers.mono (h : Recovers s Q a M p X) (hd : M ∣ W) (hl : X ≤ Z) :
    Recovers s Q a W p Z := by
  intro b hb ht
  exact h b (dvd_trans (by exact_mod_cast hd : (M:ℤ) ∣ W) hb)
    (fun q hq hq' => ht q hq (hq'.trans hl))

lemma Reads.extend (h : Reads s Q a M X k) (hl : X ≤ Z) : Reads s Q a M Z k := by
  cases h with
  | zero => exact .zero _
  | step h hp hi hu hr =>
    exact h.step hp hi (hu.trans hl) (hr.mono (dvd_refl _) hl)

lemma Reads.le (h : Reads s Q a M X k) : k ≤ X := by
  induction h with
  | zero => exact Nat.zero_le _
  | step _ _ hi hu _ ih => omega

/-- A genuine full-schedule uniqueness hypothesis is only needed to obtain
arbitrarily many recovery intervals. -/
theorem Isolated.reads (ha : Isolated s Q a M) (pos : ∀ q ∈ Q, 0 < q)
    (hr : Rigid s Q) (k : ℕ) : ∃ X, Reads s Q a M X k := by
  induction k with
  | zero => exact ⟨0,.zero 0⟩
  | succ k ih =>
    obtain ⟨X,hX⟩ := ih
    obtain ⟨p,hp,hh⟩ := ha.unbounded pos X
    obtain ⟨L,hL⟩ := ha.finite pos hr (pos p hp)
    exact ⟨max p L,hX.step hp hh (le_max_left ..)
      (Recovers.mono hL (dvd_refl _) (le_max_right ..))⟩

theorem Reads.savings (h : Reads s Q a M X k)
    (hs : 2 ≤ s) (ha : Base s Q a W Y) (hd : M ∣ W) :
    ∃ P : Finset ℕ, P.card ≤ k ∧ k ≤ P.card+Y ∧ Savings s Q a W Y X P := by
  induction h with
  | zero => exact ⟨∅,le_rfl,Nat.zero_le _,savings_empty ..⟩
  | @step L p X k h hp hl hu hr ih =>
    obtain ⟨P,h₁,h₂,hP⟩ := ih
    rcases le_or_gt p Y with hy|hy
    · have := h.le
      exact ⟨P,by omega,by omega,hP.extend (by omega)⟩
    have hn : p ∉ P := fun e => hl.not_ge (mem_late.mp (hP.1 e)).2.2
    refine ⟨insert p P,?_,?_,hP.step hs ha hp hy hl hu
      (ha.of_prefix hy (hr.mono hd le_rfl))⟩ <;> rw [card_insert_of_notMem hn] <;> omega

lemma Reads.price {C : ℕ} {P : Finset ℕ} (hs : 2 ≤ s)
    (h₁ : P.card ≤ k) (h₂ : k ≤ P.card+Y)
    (h : X*s^P.card ≤ C*(s-1)^P.card * s^count Q X) :
    X*s^k ≤ C*s^Y*(s-1)^k * s^count Q X := by
  have hp : 0 < s-1 := by omega
  calc
    _ ≤ X*s^(P.card+Y) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h₂)
    _ = X*s^P.card*s^Y := by rw [pow_add,mul_assoc]
    _ ≤ C*(s-1)^P.card * s^count Q X*s^Y := Nat.mul_le_mul_right _ h
    _ = C*s^Y*(s-1)^P.card * s^count Q X := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp h₁))

theorem Isolated.summable_recovery (ha : Isolated s Q a M)
    (hs : 2 ≤ s) (pos : ∀ q ∈ Q, 0 < q) (ht : SummableTails Q) :
    ∃ C Z : ℕ, ∀ X ≥ Z, ∀ k, Reads s Q a M X k →
        X*s^k ≤ C*(s-1)^k * s^count Q X := by
  obtain ⟨Y,hy,hY⟩ := ht (s*a.natAbs)
  have hb := ha.base pos hy
  refine ⟨4*s*(M*Y.factorial)*s^Y,2*Y,fun X hx k hr => ?_⟩
  obtain ⟨P,h₁,h₂,hP⟩ := hr.savings hs hb (dvd_mul_right ..)
  exact Reads.price hs h₁ h₂ (hP.estimate hs hb le_rfl hx (hY X)).le

end LocalTransfer.Dyadic.Profile.Cost
