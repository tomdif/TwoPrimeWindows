module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# A weighted selection rule for the simultaneous return bound

A candidate specifies a set of positions it can account for. A common
distribution hits every currently admissible candidate with probability
at least 1/1024. One position is deleted and all weights it hits are
halved. A witness surviving the entire history bounds the total number
of steps. The probability hypothesis is needed at just one step at a time.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

variable {α : Type*} {A B : Finset α} {D I : Finset ℕ} {j H n : ℕ}

def credit (N : α → Finset ℕ) (D : Finset ℕ) (a : α) : ℝ :=
  (1/2 : ℝ) ^ (D ∩ N a).card

def potential (N : α → Finset ℕ) (D : Finset ℕ) (A : Finset α) : ℝ :=
  ∑ a ∈ A, credit N D a

def covered (N : α → Finset ℕ) (D : Finset ℕ) (A : Finset α) (j : ℕ) : ℝ :=
  ∑ a ∈ A, if j ∈ N a then credit N D a else 0

variable (N : α → Finset ℕ)

lemma credit_nonneg (D : Finset ℕ) (a : α) : 0 ≤ credit N D a := by
  unfold credit
  positivity

lemma potential_sub (h : B ⊆ A) : potential N D B ≤ potential N D A :=
  sum_le_sum_of_subset_of_nonneg h (fun a _ _ => credit_nonneg _ _ a)

lemma potential_first (A : Finset α) : potential N ∅ A = A.card := by
  simp [potential,credit]

lemma potential_step (hj : j ∉ D) (A : Finset α) :
    potential N (insert j D) A = potential N D A - covered N D A j*(1/2) := by
  unfold potential covered
  rw [sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  by_cases h : j ∈ N a
  · have hn : j ∉ D ∩ N a := fun he => hj (mem_inter.mp he).1
    simp only [ite_eq_left h,credit,insert_inter_of_mem h,card_insert_of_notMem hn,pow_succ]
    ring
  · simp [credit,insert_inter_of_notMem h,h]

def Hits (I : Finset ℕ) (A : Finset α) : Prop :=
  ∃ p : ℕ → ℝ, (∀ i ∈ I, 0 ≤ p i) ∧ ∑ i ∈ I, p i = 1 ∧
    ∀ a ∈ A, 1/1024 ≤ ∑ i ∈ I, if i ∈ N a then p i else 0

lemma Hits.maximize (h : Hits N I A) (D : Finset ℕ) :
    ∃ j ∈ I, potential N D A * (1/1024) ≤ covered N D A j := by
  obtain ⟨p,hp,ht,hh⟩ := h
  have hi : I.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at ht
    norm_num at ht
  obtain ⟨j,hj,hm⟩ := I.exists_max_image (covered N D A) hi
  refine ⟨j,hj,?_⟩
  calc
    _ = ∑ a ∈ A, credit N D a * (1/1024) := sum_mul ..
    _ ≤ ∑ a ∈ A, credit N D a * ∑ i ∈ I, if i ∈ N a then p i else 0 :=
      sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hh a ha) (credit_nonneg ..)
    _ = ∑ i ∈ I, covered N D A i * p i := by
      simp only [mul_sum,covered,sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro a _
      split <;> simp
    _ ≤ ∑ i ∈ I, covered N D A j * p i :=
      sum_le_sum fun i hi' => mul_le_mul_of_nonneg_right (hm i hi') (hp i hi')
    _ = _ := by rw [← mul_sum,ht,mul_one]

theorem choose_position (h : Hits N I B) (hb : B ⊆ A) (hd : Disjoint I D) :
    ∃ j ∈ I, potential N (insert j D) B ≤ (2047/2048)*potential N D A := by
  obtain ⟨j,hj,hm⟩ := h.maximize N D
  refine ⟨j,hj,?_⟩
  rw [potential_step N (disjoint_left.mp hd hj)]
  linarith only [hm,potential_sub (D:=D) N hb]

lemma halve : (2047/2048:ℝ)^2048 ≤ 1/2 := by
  have e : (2:ℝ) ≤ (2048/2047:ℝ)^2048 := by
    have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/2047 by norm_num) 2048
    rw [show (1:ℝ)+1/2047=2048/2047 by norm_num] at h
    apply le_trans _ h
    norm_num
  rw [show (2047/2048:ℝ) = 1/(2048/2047) by norm_num,one_div_pow]
  exact one_div_le_one_div_of_le (by norm_num) e

lemma witness_lower {a : α} (ha : a ∈ A) (hn : (N a).card ≤ H) :
    (1/2:ℝ)^H ≤ potential N D A := by
  have hle : (D ∩ N a).card ≤ H := (card_le_card inter_subset_right).trans hn
  exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle).trans
    (single_le_sum (f:=credit N D) (fun x _ => credit_nonneg N D x) ha)

theorem position_bound {a : α} {K : ℕ}
    (ha : a ∈ B) (hn : (N a).card ≤ H) (hc : A.card ≤ 2^K)
    (hw : potential N D B ≤ (2047/2048)^n*potential N ∅ A) :
    n < 2048*(K+H+1) := by
  by_contra! h
  have hc' : potential N ∅ A ≤ (2:ℝ)^K := by
    rw [potential_first]
    exact_mod_cast hc
  have h₁ : (2047/2048:ℝ)^n ≤ (1/2)^(K+H+1) := by
    apply (pow_le_pow_of_le_one (by norm_num) (by norm_num) h).trans
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) halve _
  have h₂ : (1/2:ℝ)^H ≤ (1/2)^(K+H+1)*2^K :=
    (witness_lower (D:=D) N ha hn).trans (hw.trans (mul_le_mul h₁ hc'
      (sum_nonneg fun _ _ => credit_nonneg ..) (by positivity)))
  have h₃ : (1/2:ℝ)^(K+H+1)*2^K = (1/2)^H * (1/2) := by
    rw [pow_succ,pow_add]
    have he : (1/2:ℝ)^K*2^K=1 := by rw [← mul_pow]; norm_num
    calc
      _ = (1/2:ℝ)^K*2^K*((1/2)^H*(1/2)) := by ring
      _ = _ := by rw [he,one_mul]
  have hp : 0 < (1/2:ℝ)^H := by positivity
  linarith only [h₂,h₃,hp]

end
end TwoPrimeWindows.Returns
