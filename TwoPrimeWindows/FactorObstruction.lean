module
public import TwoPrimeWindows.FactorUpper
public import TwoPrimeWindows.CircleSharp

/-!
# Testing a proposed set against an adverse endpoint choice

If the selected mass is small, a subset of the exterior positions
can keep the error in the closed middle third independently of the
correction. We allow a common scaling of the representative weights.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

open Circle

variable {U V P : Finset ℕ} {x y : ℕ → Fin 1 → ℝ}
    {z K r : ℝ} {f : ℕ → ℝ}

lemma reach (hk : 0 < K) (hu : ∀ i ∈ U, f i ≤ r) (hh : K ≤ ∑ i ∈ U, f i) :
    ∃ W ⊆ U, K ≤ ∑ i ∈ W, f i ∧ ∑ i ∈ W, f i ≤ K+r := by
  induction U using Finset.induction_on with
  | empty => rw [sum_empty] at hh; exact (hk.not_ge hh).elim
  | @insert j U hj ih =>
    rcases le_or_gt K (∑ i ∈ U, f i) with h|h
    · obtain ⟨W,hw,h₀,h₁⟩ := ih (fun i hi => hu i (mem_insert_of_mem hi)) h
      exact ⟨W,hw.trans (subset_insert ..),h₀,h₁⟩
    refine ⟨_,subset_rfl,hh,?_⟩
    rw [sum_insert hj,add_comm]
    exact add_le_add h.le (hu _ (mem_insert_self ..))

lemma scaled_sum (hy : ∀ j, ∃ m : ℤ, y j 0 = f j*z + m) (V : Finset ℕ) :
    ∃ m : ℤ, pointSum y V 0 = (∑ j ∈ V, f j)*z + m := by
  choose m hm using hy
  refine ⟨∑ j ∈ V, m j,?_⟩
  simp only [pointSum,hm,sum_add_distrib,Int.cast_sum,sum_mul]

/-- A prescribed exterior can subtract weight from a target.
The same realization of the endpoints is used on both subsets. -/
lemma jumps_forbidden_signed {W A : Finset ℕ} (hz : 0 < z) (hk : K*z = 1/3) (hp : P ⊆ V)
    (hy : ∀ j, ∃ m : ℤ, y j 0 = f j*z + m)
    (hpos : ∀ j ∈ P, 0 ≤ f j)
    (hs : (∑ i ∈ P, f i) ≤ K-r)
    (hc : Completes y 3 V P) (hw : W ⊆ V \ P)
    (ha : A ⊆ V \ P)
    (h₀ : K ≤ (∑ i ∈ W, f i) - ∑ i ∈ A, f i)
    (h₁ : (∑ i ∈ W, f i) - ∑ i ∈ A, f i ≤ K+r) : False := by
  let C := P ∪ W
  obtain ⟨B,hb,he⟩ := hc C (union_subset hp (hw.trans sdiff_subset)) A ha
  have hd : Disjoint P W := disjoint_left.mpr fun i hi hi' => (mem_sdiff.mp (hw hi')).2 hi
  have h₂ : (∑ i ∈ C, f i) = (∑ i ∈ P, f i) + ∑ i ∈ W, f i := sum_union hd
  have h₃ := sum_le_sum_of_subset_of_nonneg hb (f:=f) (fun i hi _ => hpos _ hi)
  have h₄ : 0 ≤ ∑ i ∈ B, f i := sum_nonneg fun i hi => hpos i (hb hi)
  have h₅ : K ≤ (∑ i ∈ C, f i) - (∑ i ∈ A, f i) - ∑ i ∈ B, f i := by linarith only [h₀,h₂,h₃]
  have h₆ : (∑ i ∈ C, f i) - (∑ i ∈ A, f i) - ∑ i ∈ B, f i ≤ 2*K := by linarith only [h₁,h₂,h₄,hs]
  have hr : 1/3 ≤ circleDist ((∑ i ∈ A, f i)*z + (∑ i ∈ B, f i)*z - (∑ i ∈ C, f i)*z) := by
    apply reject
    · linarith only [hk,mul_le_mul_of_nonneg_right h₅ hz.le]
    linarith only [hk,mul_le_mul_of_nonneg_right h₆ hz.le]
  obtain ⟨m,hm⟩ := scaled_sum hy B
  obtain ⟨n,hn'⟩ := scaled_sum hy C
  obtain ⟨a,ha'⟩ := scaled_sum hy A
  have h := he 0
  rw [ha',hm,hn',
    show (∑ i ∈ A, f i)*z + a + ((∑ i ∈ B, f i)*z + m) - ((∑ i ∈ C, f i)*z + n) =
      (∑ i ∈ A, f i)*z + (∑ i ∈ B, f i)*z - (∑ i ∈ C, f i)*z + ↑(a+m-n) by
        push_cast; ring,dist_move] at h
  norm_num at h
  exact hr.not_gt h

lemma jumps_forbidden {W : Finset ℕ} (hz : 0 < z) (hk : K*z = 1/3) (hp : P ⊆ V)
    (hy : ∀ j, ∃ m : ℤ, y j 0 = f j*z + m)
    (hpos : ∀ j ∈ P, 0 ≤ f j)
    (hs : (∑ i ∈ P, f i) ≤ K-r)
    (hc : Completes y 3 V P) (hw : W ⊆ V \ P)
    (h₀ : K ≤ ∑ i ∈ W, f i) (h₁ : ∑ i ∈ W, f i ≤ K+r) : False := by
  exact jumps_forbidden_signed hz hk hp hy hpos hs hc hw (empty_subset _)
    (by simpa using h₀) (by simpa using h₁)

lemma blocked (hz : 0 < z) (hk : K*z = 1/3) (hp : P ⊆ V)
    (hy : ∀ j, ∃ m : ℤ, y j 0 = f j*z + m)
    (hpos : ∀ j ∈ P, 0 ≤ f j)
    (hs : (∑ i ∈ P, f i) ≤ K-r)
    (hu : ∀ i ∈ V \ P, f i ≤ r)
    (hc : Completes y 3 V P) :
    ∑ i ∈ V \ P, f i < K := by
  by_contra! hn
  have hk' : 0 < K := pos_of_mul_pos_left (by rw [hk]; norm_num) hz.le
  obtain ⟨W,hw,h₀,h₁⟩ := reach hk' hu hn
  exact jumps_forbidden hz hk hp hy hpos hs hc hw h₀ h₁

/-- First approach K using the large positions, then use the
remaining small ones to make the overshoot at most one. -/
lemma reach_fine {S : Finset ℕ} {B : ℝ} (hn : 0 ≤ B) (hk : 0 < K-B) (hs : S ⊆ U)
    (hf : ∀ j ∈ S, f j ≤ 1) (hu : ∀ j ∈ U, f j ≤ B)
    (hm : B ≤ ∑ j ∈ S, f j) (hh : K ≤ ∑ j ∈ U, f j) :
    ∃ W ⊆ U, K ≤ ∑ j ∈ W, f j ∧ ∑ j ∈ W, f j ≤ K+1 := by
  have h : ∃ D ⊆ U \ S, (∑ j ∈ D, f j) ≤ K ∧ K-(∑ j ∈ D, f j) ≤ ∑ j ∈ S, f j := by
    rcases le_or_gt K (∑ j ∈ U \ S, f j) with ht|ht
    · obtain ⟨D,hd,h₀,h₁⟩ := reach hk (fun i hi => hu i (mem_sdiff.mp hi).1)
        (show K-B ≤ ∑ j ∈ U \ S, f j by linarith)
      exact ⟨D,hd,by linarith only [h₁],by linarith only [h₀,hm]⟩
    exact ⟨_,subset_rfl,ht.le,by linarith only [hh,sum_sdiff (f:=f) hs]⟩
  obtain ⟨D,hd,h₀,h₁⟩ := h
  rcases h₀.eq_or_lt with he|he
  · exact ⟨D,hd.trans sdiff_subset,he.ge,by linarith only [he]⟩
  obtain ⟨A,ha,h₂,h₃⟩ := reach (sub_pos.mpr he) hf h₁
  have hdis : Disjoint D A := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (hd hi)).2 (ha hj)
  refine ⟨D ∪ A,union_subset (hd.trans sdiff_subset) (ha.trans hs),?_⟩
  rw [sum_union hdis]
  constructor <;> linarith only [h₂,h₃]

/-- At each position one of the endpoints realizes a given value. -/
def Admissible (x : ℕ → Fin 1 → ℝ) (z : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ j, (∃ m : ℤ, x j 0 = f j*z + m) ∨ (∃ m : ℤ, x (j+1) 0 = f j*z + m)

lemma Admissible.forbid_signed {g : ℕ → ℝ} {n : ℕ} (hf : Admissible x z f)
    (hg : Admissible x z g) (hz : 0 < z) (hk : K*z = 1/3)
    (hf' : ∀ i, 0 ≤ f i)
    (hc : Endpoints x n P) (hs : ∑ i ∈ range n ∩ P, f i ≤ K-r) :
    ∀ W ⊆ range n \ P, ∀ A ⊆ range n \ P,
      K ≤ (∑ i ∈ W, g i) - ∑ i ∈ A, g i → K+r < (∑ i ∈ W, g i) - ∑ i ∈ A, g i := by
  classical
  let q : ℕ → ℝ := fun i => if i ∈ P then f i else g i
  have hq : Admissible x z q := by intro i; unfold q; split; exact hf _; exact hg _
  let e := fun i => ∃ m : ℤ, x (i+1) 0 = q i*z + m
  let Y := fun j => if e j then x (j+1) else x j
  have hh (j : ℕ) : ∃ m : ℤ, Y j 0 = q j*z + m := by
    unfold Y
    split
    · assumption
    next he => exact (hq j).resolve_right he
  have he : range n \ (range n ∩ P) = range n \ P := by ext; simp
  intro W hw A ha h₀
  by_contra! h₁
  have he' (D : Finset ℕ) (hd : D ⊆ range n \ P) : (∑ i ∈ D, g i) = ∑ i ∈ D, q i :=
    sum_congr rfl fun j hj => (ite_eq_right (mem_sdiff.mp (hd hj)).2).symm
  rw [he' W hw,he' A ha] at h₀ h₁
  refine jumps_forbidden_signed hz hk inter_subset_left hh (r:=r) ?_ ?_ (hc e)
    (by rw [he]; exact hw) (by rw [he]; exact ha) h₀ h₁
  · intro i hi
    simpa only [q,ite_eq_left (mem_inter.mp hi).2] using hf' i
  · rw [sum_congr rfl (g:=f) (fun i hi => ite_eq_left (mem_inter.mp hi).2)]
    exact hs

lemma Admissible.forbid {g : ℕ → ℝ} {n : ℕ} (hf : Admissible x z f)
    (hg : Admissible x z g) (hz : 0 < z) (hk : K*z = 1/3)
    (hf' : ∀ i, 0 ≤ f i)
    (hc : Endpoints x n P) (hs : ∑ i ∈ range n ∩ P, f i ≤ K-r) :
    ∀ W ⊆ range n \ P, K ≤ ∑ i ∈ W, g i → K+r < ∑ i ∈ W, g i := by
  intro W hw hW
  simpa using hf.forbid_signed hg hz hk hf' hc hs W hw ∅ (empty_subset _) (by simpa using hW)

lemma Admissible.test {g : ℕ → ℝ} {n : ℕ} (hf : Admissible x z f)
    (hg : Admissible x z g) (hz : 0 < z) (hk : K*z = 1/3)
    (hf' : ∀ i, 0 ≤ f i) (hg' : ∀ i, g i ≤ r)
    (hc : Endpoints x n P) (hs : ∑ i ∈ range n ∩ P, f i ≤ K-r) :
    ∑ i ∈ range n \ P, g i < K := by
  by_contra! hn
  have hk' : 0 < K := pos_of_mul_pos_left (by rw [hk]; norm_num) hz.le
  obtain ⟨W,hw,h₀,h₁⟩ := reach hk' (fun i _ => hg' i) hn
  exact h₁.not_gt (hf.forbid hg hz hk hf' hc hs W hw h₀)

end Factor.Scalar

end
end TwoPrimeWindows.Returns
