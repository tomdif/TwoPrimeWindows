module
public import TwoPrimeWindows.ReturnCompletion

/-!
# Two ways to complete a word on one circle

For radius one third, a large total distance on the selected positions
covers the entire circle. A small total distance on the remaining
positions allows a direct copy of the target.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Circle

variable {x : ℕ → Fin 1 → ℝ} {I P U V A B C : Finset ℕ}
    {j m n b : ℕ} {y z : ℝ}

def t (x : ℕ → Fin 1 → ℝ) (j : ℕ) := circleDist (x j 0)
def total (x : ℕ → Fin 1 → ℝ) (P : Finset ℕ) := ∑ j ∈ P, t x j

lemma nonneg (x : ℕ → Fin 1 → ℝ) (j : ℕ) : 0 ≤ t x j := circleDist_nonneg _

lemma total_nonneg (x : ℕ → Fin 1 → ℝ) (P : Finset ℕ) : 0 ≤ total x P :=
  sum_nonneg fun _ _ => nonneg ..

lemma dot_one (y : Fin 1 → ℝ) : dot (1 : Frequency 1) y = y 0 := by
  simp [dot]

lemma at_one (x : ℕ → Fin 1 → ℝ) (V : Finset ℕ) : variation x V 1 = total x V := by
  simp only [variation,total,t,dot_one]

lemma dist_move (y : ℝ) (m : ℤ) : circleDist (y+m) = circleDist y := by
  have h : circleDist (m:ℝ) = 0 := by
    refine le_antisymm (close_iff.mp ⟨m,?_⟩) (circleDist_nonneg _)
    simp
  apply le_antisymm
  · exact (circleDist_add ..).trans (by rw [h,add_zero])
  have hh := (close_iff.mpr (le_refl (circleDist (y+(m:ℝ))))).sub
    (close_iff.mpr h.le)
  simpa only [add_sub_cancel_right,add_zero] using close_iff.mp hh

lemma dist_lift (y z : ℝ) : circleDist (y + lift z) = circleDist (y + z) := by
  rw [lift,← add_sub_assoc,sub_eq_add_neg,← Int.cast_neg,dist_move]

/-- The available open interval of shifts grows by exactly the
absolute value of the next centered representative. -/
theorem arc (x : ℕ → Fin 1 → ℝ) (P : Finset ℕ) :
    ∃ a : ℝ, ∀ y : ℝ, a < y → y < a + total x P + 2/3 →
      ∃ B ⊆ P, circleDist (y + pointSum x B 0) < 1/3 := by
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨-(1/3),fun y hl hu => ⟨∅,subset_rfl,?_⟩⟩
    simp only [total,sum_empty] at hu
    simp only [pointSum,sum_empty,add_zero]
    have he : |y| < 1/3 := abs_lt.mpr ⟨hl,by linarith only [hu]⟩
    exact (close_iff.mp (show Close |y| y from ⟨0,by simp⟩)).trans_lt he
  | @insert j P hj ih =>
    obtain ⟨a,ha⟩ := ih
    let z := lift (x j 0)
    have he : total x (insert j P) = |z| + total x P := sum_insert hj
    have hh : -(1/2) ≤ z ∧ z < 1/2 := lift_bounds _
    have hn := total_nonneg x P
    refine ⟨a - max z 0,fun y hl hu => ?_⟩
    have hf : a < y ∧ y < a + total x P + 2/3 ∨
        a < y+z ∧ y+z < a + total x P + 2/3 := by
      rw [he] at hu
      rcases le_total 0 z with hz|hz
      · rw [max_eq_left hz] at hl hu
        rw [abs_of_nonneg hz] at hu
        by_cases h : a < y
        · exact .inl ⟨h,by linarith⟩
        exact .inr ⟨by linarith,by linarith⟩
      rw [max_eq_right hz] at hl hu
      rw [abs_of_nonpos hz] at hu
      by_cases h : y < a + total x P + 2/3
      · exact .inl ⟨by linarith,h⟩
      exact .inr ⟨by linarith,by linarith⟩
    rcases hf with h|h
    · obtain ⟨B,hb,hw⟩ := ha y h.1 h.2
      exact ⟨B,hb.trans (subset_insert ..),hw⟩
    obtain ⟨B,hb,hw⟩ := ha (y+z) h.1 h.2
    refine ⟨insert j B,insert_subset_insert _ hb,?_⟩
    rw [show pointSum x (insert j B) 0 = x j 0 + pointSum x B 0 from
      sum_insert (fun h => hj (hb h))]
    rw [show y+z+pointSum x B 0 = (y+pointSum x B 0) + lift (x j 0) by unfold z; ring,
      dist_lift] at hw
    simpa only [add_comm,add_left_comm,add_assoc] using hw

theorem large (h : 1/3 < total x P) : Completes x 3 V P := by
  obtain ⟨a,ha⟩ := arc x P
  intro C _ A _
  let y := pointSum x A 0 - pointSum x C 0
  let m : ℤ := 1 - ⌈y-a⌉
  have hg : a < y+(m:ℝ) ∧ y+(m:ℝ) ≤ a+1 := by
    unfold m
    push_cast
    constructor <;> linarith only [Int.le_ceil (y-a),Int.ceil_lt_add_one (y-a)]
  obtain ⟨B,hb,hw⟩ := ha (y+m) hg.1 (by linarith only [hg.2,h])
  refine ⟨B,hb,fun i => ?_⟩
  rw [Subsingleton.elim i (0 : Fin 1)]
  rw [show y + (m:ℝ) + pointSum x B 0 =
      pointSum x A 0 + pointSum x B 0 - pointSum x C 0 + m by unfold y; ring,
    dist_move] at hw
  norm_num
  exact hw

theorem small (h : total x (V \ P) < 1/3) : Completes x 3 V P := by
  intro C hc A ha
  refine ⟨C ∩ P,inter_subset_right,fun i => ?_⟩
  rw [Subsingleton.elim i (0 : Fin 1)]
  have hu := phase_difference (x:=x) (k:=1) ha
    (show C ∩ (V \ P) ⊆ V \ P from inter_subset_right)
  rw [dot_one,Pi.sub_apply,at_one] at hu
  have he := pointSum_split x hc (show P ⊆ P from subset_rfl)
  simp only [sdiff_self] at he
  have he' : pointSum x C 0 = pointSum x (C ∩ (V \ P)) 0 + pointSum x (C ∩ P) 0 := by
    simpa [pointSum] using congrFun he 0
  rw [he',show pointSum x A 0 + pointSum x (C ∩ P) 0 -
      (pointSum x (C ∩ (V \ P)) 0 + pointSum x (C ∩ P) 0) =
      pointSum x A 0 - pointSum x (C ∩ (V \ P)) 0 by ring]
  norm_num
  exact hu.trans_lt h

/-- This estimate needs no equations of motion. -/
theorem length_bound (x : ℕ → Fin 1 → ℝ) (V : Finset ℕ) :
    ∃ P ⊆ V, P.card ≤ V.card / 2 + 1 ∧ Completes x 3 V P := by
  by_cases h : ∃ P ⊆ V, P.card ≤ V.card/2+1 ∧ 1/3 < total x P
  · obtain ⟨P,hp,hs,hu⟩ := h
    exact ⟨P,hp,hs,large hu⟩
  push Not at h
  by_cases hx : ∃ j ∈ V, 0 < t x j
  · obtain ⟨j,hj,hp⟩ := hx
    have hv := card_pos.mpr (show V.Nonempty from ⟨j,hj⟩)
    obtain ⟨U,hu,hc⟩ := exists_subset_card_eq
      (show V.card/2 ≤ (V.erase j).card by rw [card_erase_of_mem hj]; omega)
    have hs := hu.trans (erase_subset ..)
    have hn : j ∉ U := fun he => notMem_erase _ _ (hu he)
    have ht := h (insert j U) (insert_subset hj hs)
      (by rw [card_insert_of_notMem hn,hc])
    rw [total,sum_insert hn] at ht
    refine ⟨V \ U,sdiff_subset,?_,small ?_⟩
    · rw [card_sdiff_of_subset hs,hc]
      omega
    rw [Finset.sdiff_sdiff_eq_self hs,total]
    linarith only [ht,hp]
  push Not at hx
  refine ⟨∅,empty_subset _,by simp,small ?_⟩
  rw [sdiff_empty]
  exact (sum_nonpos hx).trans_lt (by norm_num)

lemma carry_sum (o : Orbit x b) (h : o.carry 1 j ≠ 0) :
    1 ≤ (b:ℝ)*t x j + t x (j+1) := by
  have he : 1 ≤ |(o.carry 1 j:ℝ)| := by
    have hp : 1 ≤ |o.carry 1 j| := by have := abs_pos.mpr h; omega
    exact_mod_cast hp
  rw [o.centered,dot_one,dot_one] at he
  apply (he.trans (abs_sub ..)).trans
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact add_le_add (mul_le_mul_of_nonneg_right (o.scale_bounds j).2 (abs_nonneg _)) le_rfl

def jumps (o : Orbit x b) (n : ℕ) :=
  (range n).filter fun j => j+1 < n ∧ o.carry 1 j ≠ 0

lemma jumps_card (o : Orbit x b)
    (h : ∀ P ⊆ range n, P.card ≤ (b+1)/3+1 → total x P ≤ 1/3) :
    (jumps o n).card ≤ (b+1)/3 := by
  by_contra! hm
  obtain ⟨P,hp,hc⟩ := exists_subset_card_eq hm
  let Q := P.image (fun i => i+1)
  have hu : Q ⊆ range n := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (mem_filter.mp (hp hj)).2.1
  have h₁ := h P (hp.trans (filter_subset ..)) hc.le
  have h₂ := h Q hu (card_image_le.trans hc.le)
  have hi : Set.InjOn (fun i : ℕ => i+1) ↑P := fun _ _ _ _ he => Nat.add_right_cancel he
  have hw := sum_le_sum (s:=P) (fun j hj => carry_sum o (mem_filter.mp (hp hj)).2.2)
  rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,← mul_sum,← sum_image hi] at hw
  have hlt : (b:ℝ)+1 < 3*(P.card:ℝ) := by exact_mod_cast (show b+1 < 3*P.card by omega)
  unfold total at h₁ h₂
  unfold Q at h₂
  linarith only [hw,h₂,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) b),hlt]

lemma doubles (o : Orbit x b) (h : o.carry 1 j = 0) : 2*t x j ≤ t x (j+1) := by
  have hh := o.centered 1 j
  rw [h,Int.cast_zero,eq_comm,sub_eq_zero,dot_one,dot_one] at hh
  unfold t circleDist
  rw [← hh,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (o.scale j))]
  exact mul_le_mul_of_nonneg_right (o.scale_bounds j).1 (abs_nonneg _)

lemma zero_start (o : Orbit x b) (h : t x 0 = 0) (j : ℕ) : t x j = 0 := by
  induction j with
  | zero => exact h
  | succ j ih =>
    have hh := o.upper_step 1 j
    rw [dot_one,dot_one,show circleDist (x j 0) = 0 from ih,mul_zero] at hh
    exact le_antisymm hh (nonneg ..)

lemma multiplier_bound (o : Orbit x b) (hn : 0 < n) :
    ∃ P ⊆ range n, P.card ≤ (b+1)/3+1 ∧ Completes x 3 (range n) P := by
  by_cases h : ∃ P ⊆ range n, P.card ≤ (b+1)/3+1 ∧ 1/3 < total x P
  · obtain ⟨P,hp,hs,hu⟩ := h
    exact ⟨P,hp,hs,large hu⟩
  push Not at h
  let P := insert (n-1) (jumps o n)
  let U := range n \ P
  have hp : P ⊆ range n := insert_subset (mem_range.mpr (by omega)) (filter_subset ..)
  have hs : P.card ≤ (b+1)/3+1 :=
    (card_insert_le ..).trans (Nat.add_le_add_right (jumps_card o h) _)
  refine ⟨P,hp,hs,small ?_⟩
  by_cases hx : t x 0 = 0
  · rw [total,sum_eq_zero (fun j _ => zero_start o hx j)]
    norm_num
  have hd (j : ℕ) (hj : j ∈ U) : j+1 < n ∧ o.carry 1 j = 0 := by
    obtain ⟨hj,hnj⟩ := mem_sdiff.mp hj
    have hh := mem_range.mp hj
    have hh' : j ≠ n-1 := fun h' => hnj (mem_insert.mpr (.inl h'))
    exact ⟨by omega,by_contra fun hf => hnj (mem_insert.mpr
      (.inr (mem_filter.mpr ⟨hj,by omega,hf⟩)))⟩
  have hu : U.image (fun j => j+1) ⊆ (range n).erase 0 := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_erase.mpr ⟨by omega,mem_range.mpr (hd i hi).1⟩
  have hi : Set.InjOn (fun i : ℕ => i+1) ↑U := fun _ _ _ _ he => Nat.add_right_cancel he
  have hw := sum_le_sum (s:=U) (fun j hj => doubles o (hd j hj).2)
  rw [← mul_sum,← sum_image hi] at hw
  have hh := hw.trans (sum_le_sum_of_subset_of_nonneg hu (fun j _ _ => nonneg x j))
  have he : total x U + total x P = total x (range n) := sum_sdiff hp
  have h₀ : (∑ j ∈ (range n).erase 0, t x j) + t x 0 = total x (range n) :=
    sum_erase_add _ _ (mem_range.mpr hn)
  change total x U < _
  change 2*total x U ≤ _ at hh
  linarith only [hh,he,h₀,h P hp hs,lt_of_le_of_ne (nonneg x 0) (Ne.symm hx)]

def worst (b n : ℕ) := if n = 0 then 0 else min (n/2) ((b+1)/3) + 1

theorem upper (o : Orbit x b) (n : ℕ) :
    ∃ P ⊆ range n, P.card ≤ worst b n ∧ Completes x 3 (range n) P := by
  rcases n.eq_zero_or_pos with rfl|hn
  · exact ⟨∅,empty_subset _,by simp,small (by norm_num [total])⟩
  rw [worst,ite_eq_right hn.ne']
  rcases le_total (n/2) ((b+1)/3) with h|h
  · rw [min_eq_left h]
    simpa only [card_range] using length_bound x (range n)
  rw [min_eq_right h]
  exact multiplier_bound o hn

end Circle

end
end TwoPrimeWindows.Returns
