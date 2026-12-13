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
  let C := P ∪ W
  obtain ⟨B,hb,he⟩ := hc C (union_subset hp (hw.trans sdiff_subset)) ∅ (empty_subset _)
  have hd : Disjoint P W := disjoint_left.mpr fun i hi hi' => (mem_sdiff.mp (hw hi')).2 hi
  have h₂ : (∑ i ∈ C, f i) = (∑ i ∈ P, f i) + ∑ i ∈ W, f i := sum_union hd
  have h₃ := sum_le_sum_of_subset_of_nonneg hb (f:=f) (fun i hi _ => hpos _ hi)
  have h₄ : 0 ≤ ∑ i ∈ B, f i := sum_nonneg fun i hi => hpos i (hb hi)
  have h₅ : K ≤ (∑ i ∈ C, f i) - ∑ i ∈ B, f i := by linarith only [h₀,h₂,h₃]
  have h₆ : (∑ i ∈ C, f i) - ∑ i ∈ B, f i ≤ 2*K := by linarith only [h₁,h₂,h₄,hs]
  have hr : 1/3 ≤ circleDist ((∑ i ∈ B, f i)*z - (∑ i ∈ C, f i)*z) := by
    apply reject
    · linarith only [hk,mul_le_mul_of_nonneg_right h₅ hz.le]
    linarith only [hk,mul_le_mul_of_nonneg_right h₆ hz.le]
  obtain ⟨m,hm⟩ := scaled_sum hy B
  obtain ⟨n,hn'⟩ := scaled_sum hy C
  have h := he 0
  rw [show pointSum y ∅ 0 = 0 from sum_empty,zero_add,hm,hn',
    show (∑ i ∈ B, f i)*z + m - ((∑ i ∈ C, f i)*z + n) =
      (∑ i ∈ B, f i)*z - (∑ i ∈ C, f i)*z + ↑(m-n) by push_cast; ring,dist_move] at h
  norm_num at h
  exact hr.not_gt h

/-- At each position one of the endpoints realizes a given value. -/
def Admissible (x : ℕ → Fin 1 → ℝ) (z : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ j, (∃ m : ℤ, x j 0 = f j*z + m) ∨ (∃ m : ℤ, x (j+1) 0 = f j*z + m)

lemma Admissible.test {g : ℕ → ℝ} {n : ℕ} (hf : Admissible x z f)
    (hg : Admissible x z g) (hz : 0 < z) (hk : K*z = 1/3)
    (hf' : ∀ i, 0 ≤ f i) (hg' : ∀ i, g i ≤ r)
    (hc : Endpoints x n P) (hs : ∑ i ∈ range n ∩ P, f i ≤ K-r) :
    ∑ i ∈ range n \ P, g i < K := by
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
  have he' : (∑ i ∈ range n \ P, g i) = ∑ i ∈ range n \ (range n ∩ P), q i := by
    rw [he]
    exact sum_congr rfl fun j hj => (ite_eq_right (mem_sdiff.mp hj).2).symm
  rw [he']
  refine blocked hz hk inter_subset_left hh (r:=r) ?_ ?_ ?_ (hc e)
  · intro i hi
    simpa only [q,ite_eq_left (mem_inter.mp hi).2] using hf' i
  · rw [sum_congr rfl (g:=f) (fun i hi => ite_eq_left (mem_inter.mp hi).2)]
    exact hs
  · rw [he]
    intro i hi
    simpa only [q,ite_eq_right (mem_sdiff.mp hi).2] using hg' i

end Factor.Scalar

end
end TwoPrimeWindows.Returns
