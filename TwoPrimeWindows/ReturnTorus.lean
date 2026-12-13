module
public import TwoPrimeWindows.ReturnHistory
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

/-!
# The geometric extension rule for real torus coordinates

A signed approximation uses the difference of two subset sums.
Separation is tested modulo one in every coordinate. We use a
partition with 2^u intervals per coordinate, for delta >= 2^(-u).
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section
variable {d u : ℕ} {δ : ℝ} {A B C V : Finset ℕ} {j : ℕ}
  {x : ℕ → Fin d → ℝ}

def Close (δ x : ℝ) := ∃ z : ℤ, |x-(z:ℝ)| ≤ δ

def pointSum (x : ℕ → Fin d → ℝ) (A : Finset ℕ) (i : Fin d) : ℝ :=
  ∑ a ∈ A, x a i

def nearSum (x : ℕ → Fin d → ℝ) (δ : ℝ) (A B : Finset ℕ) :=
  ∀ i, Close δ (pointSum x A i - pointSum x B i)

def Approx (x : ℕ → Fin d → ℝ) (δ : ℝ) (A : Finset ℕ) (j : ℕ) :=
  ∃ B ⊆ A, ∃ C ⊆ A, ∀ i, Close δ (x j i + pointSum x B i - pointSum x C i)

def Separated (x : ℕ → Fin d → ℝ) (δ : ℝ) (A : Finset ℕ) :=
  ∀ B ⊆ A, ∀ C ⊆ A, nearSum x δ B C → B=C

lemma nearSum.symm (h : nearSum x δ A B) : nearSum x δ B A := by
  intro i
  obtain ⟨z,hz⟩ := h i
  refine ⟨-z,?_⟩
  rw [Int.cast_neg,show pointSum x B i - pointSum x A i - - (z:ℝ) =
    -(pointSum x A i - pointSum x B i - (z:ℝ)) by ring,abs_neg]
  exact hz

lemma pointSum.erase (hj : j ∈ B) (i : Fin d) :
    pointSum x B i = x j i + pointSum x (B.erase j) i :=
  (add_sum_erase B (fun a => x a i) hj).symm

lemma approx_of_close (h : nearSum x δ B C) (hb : B ⊆ insert j A)
    (hj : j ∈ B) (hc : C ⊆ A) : Approx x δ A j := by
  refine ⟨B.erase j,subset_insert_iff.mp hb,C,hc,fun i => ?_⟩
  rw [← pointSum.erase hj i]
  exact h i

lemma Separated.attach_point (h : Separated x δ A) (hn : ¬ Approx x δ A j) :
    Separated x δ (insert j A) := by
  intro B hb C hc he
  have hb' := subset_insert_iff.mp hb
  have hc' := subset_insert_iff.mp hc
  by_cases h₁ : j ∈ B
  · by_cases h₂ : j ∈ C
    · have hw : nearSum x δ (B.erase j) (C.erase j) := by
        intro i
        have hi := he i
        rw [pointSum.erase h₁ i,pointSum.erase h₂ i,add_sub_add_left_eq_sub] at hi
        exact hi
      have hh := congrArg (insert j) (h _ hb' _ hc' hw)
      rwa [insert_erase h₁,insert_erase h₂] at hh
    · rw [erase_eq_of_notMem h₂] at hc'
      exact False.elim (hn (approx_of_close he hb h₁ hc'))
  · rw [erase_eq_of_notMem h₁] at hb'
    by_cases h₂ : j ∈ C
    · exact False.elim (hn (approx_of_close he.symm hc h₂ hb'))
    · rw [erase_eq_of_notMem h₂] at hc'
      exact h _ hb' _ hc' he

def box (u : ℕ) (y : ℝ) : Fin (2^u) :=
  ⟨⌊((2^u : ℕ) : ℝ) * Int.fract y⌋₊,by
    apply (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _))).mpr
    exact mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one y)⟩

lemma close_of_box {y z : ℝ} (hu : 1 ≤ ((2^u : ℕ) : ℝ) * δ)
    (he : box u y = box u z) : Close δ (y-z) := by
  let T := ((2^u : ℕ) : ℝ)
  have hp : 0 < T := by unfold T; positivity
  have he' : ⌊T * Int.fract y⌋₊ = ⌊T * Int.fract z⌋₊ := congrArg Fin.val he
  have h₁ := Nat.floor_le (mul_nonneg hp.le (Int.fract_nonneg y))
  have h₂ := Nat.floor_le (mul_nonneg hp.le (Int.fract_nonneg z))
  have h₃ := Nat.lt_floor_add_one (T * Int.fract y)
  have h₄ := Nat.lt_floor_add_one (T * Int.fract z)
  rw [he'] at h₁ h₃
  have h₅ : |Int.fract y-Int.fract z| ≤ δ := by
    apply le_of_mul_le_mul_left _ hp
    rw [← abs_of_pos hp,← abs_mul,mul_sub,abs_le]
    change 1 ≤ T * δ at hu
    have hpp := abs_of_pos hp
    rw [hpp]
    constructor <;> linarith
  refine ⟨⌊y⌋-⌊z⌋,?_⟩
  rw [Int.cast_sub,show y-z-((⌊y⌋:ℝ)-(⌊z⌋:ℝ))=Int.fract y-Int.fract z by
    unfold Int.fract; ring]
  exact h₅

lemma Separated.size (h : Separated x δ A) (hu : 1 ≤ ((2^u : ℕ) : ℝ) * δ) :
    A.card ≤ d*u := by
  let f : Finset ℕ → Fin d → Fin (2^u) := fun B i => box u (pointSum x B i)
  have hcard : A.powerset.card ≤ (univ : Finset (Fin d → Fin (2^u))).card := by
    apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
    intro B hb C hc he
    exact h B (mem_powerset.mp hb) C (mem_powerset.mp hc)
      (fun i => close_of_box hu (congrFun he i))
  rw [card_powerset,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    ← pow_mul,Nat.mul_comm u] at hcard
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard

def torusRule (x : ℕ → Fin d → ℝ) (V : Finset ℕ)
    (hu : 1 ≤ ((2^u : ℕ) : ℝ) * δ) : ExtensionRule (Approx x δ) V (d*u) where
  free := Separated x δ
  empty := by
    intro B hb C hc _
    rw [subset_empty.mp hb,subset_empty.mp hc]
  mono := by
    rintro A B j h ⟨S,hS,T,hT,ht⟩
    exact ⟨S,hS.trans h,T,hT.trans h,ht⟩
  extend := fun _ h _ _ hn => h.attach_point hn
  size := fun _ _ h => h.size hu

/-- The cardinality bound for one-position steps in a real torus. -/
theorem torus_history_bound {H L t n : ℕ} {S : Finset (Finset ℕ)} {D : Finset ℕ}
    (h : History (Approx x δ) V H (d*u) L S D n)
    (hu : 1 ≤ ((2^u : ℕ) : ℝ) * δ) (ht : V.card+1 ≤ 2^t) :
    n < 2048*(t*(d*u*L)+(2*H+1)*(d*u*L)+1) :=
  h.bound (torusRule x V hu) ht

end
end TwoPrimeWindows.Returns
