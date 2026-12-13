module
public import TwoPrimeWindows.CostRecovery

/-!
# Earliest finish gives the maximum number of recoveries

After processing X, keep just the best count and the least possible
end of a collection that attains that count.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Cost

open Finset
open scoped Classical

variable {Q : Set ℕ} {s M X R L U k p : ℕ} {a : ℤ}

/-- The interval (L, X] contains a test recovered by X. -/
def Success (s : ℕ) (Q : Set ℕ) (a : ℤ) (M L X : ℕ) : Prop :=
  ∃ p ∈ Q, L < p ∧ p ≤ X ∧ Recovers s Q a M p X

/-- A best count R up to X, with the earliest possible finish L. -/
structure Optimum (s : ℕ) (Q : Set ℕ) (a : ℤ) (M X R L : ℕ) : Prop where
  bounded : L ≤ X
  feasible : Reads s Q a M L R
  bound : ∀ U ≤ X, ∀ k, Reads s Q a M U k → k ≤ R ∧ (k = R → L ≤ U)

lemma Optimum.start : Optimum s Q a M 0 0 0 := by
  refine ⟨le_rfl,.zero _,fun U hu k h => ⟨h.le.trans hu,fun _ => Nat.zero_le _⟩⟩

lemma Optimum.possible (h : Optimum s Q a M X R L)
    (hr : Reads s Q a M (X+1) k) :
    k ≤ R ∨ (k = R+1 ∧ Success s Q a M L (X+1)) := by
  cases hr with
  | zero => exact .inl (Nat.zero_le _)
  | @step V p _ n h' hp hl hu hc =>
    obtain ⟨h₁,h₂⟩ := h.bound V (by omega) n h'
    rcases h₁.eq_or_lt with rfl|he
    · exact .inr ⟨rfl,p,hp,(h₂ rfl).trans_lt hl,hu,hc⟩
    exact .inl he

lemma Optimum.win (h : Optimum s Q a M X R L) (he : Success s Q a M L (X+1)) :
    Optimum s Q a M (X+1) (R+1) (X+1) := by
  obtain ⟨p,hp,hl,hu,hc⟩ := he
  refine ⟨le_rfl,h.feasible.step hp hl hu hc,fun U hU k hr => ?_⟩
  rcases hU.eq_or_lt with rfl|h'
  · have := h.possible hr
    exact ⟨by omega,fun _ => le_rfl⟩
  have := (h.bound U (by omega) k hr).1
  exact ⟨by omega,by omega⟩

lemma Optimum.wait (h : Optimum s Q a M X R L) (he : ¬ Success s Q a M L (X+1)) :
    Optimum s Q a M (X+1) R L := by
  have hu := h.bounded.trans (Nat.le_succ _)
  refine ⟨hu,h.feasible,fun U hU k hr => ?_⟩
  rcases hU.eq_or_lt with rfl|h'
  · exact ⟨(h.possible hr).resolve_right (fun hw => he hw.2),fun _ => hu⟩
  exact h.bound U (by omega) k hr

/-- Store count first and last finish second. -/
noncomputable def greedy (s : ℕ) (Q : Set ℕ) (a : ℤ) (M : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | X+1 =>
    let t := greedy s Q a M X
    if Success s Q a M t.2 (X+1) then (t.1+1,X+1) else t

theorem greedy_optimal (s : ℕ) (Q : Set ℕ) (a : ℤ) (M X : ℕ) :
    Optimum s Q a M X (greedy s Q a M X).1 (greedy s Q a M X).2 := by
  induction X with
  | zero => exact Optimum.start
  | succ X ih =>
    rw [greedy]
    split
    · exact ih.win (by assumption)
    exact ih.wait (by assumption)

end LocalTransfer.Dyadic.Profile.Cost
