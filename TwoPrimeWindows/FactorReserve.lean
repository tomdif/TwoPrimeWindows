module
public import TwoPrimeWindows.FactorAdjust
public import TwoPrimeWindows.FactorFine

/-!
# Reserving the ends of periods

Complete periods have equally many copies of each slot. When a large
step is needed we first take the final slot, whose alternative weight
is tiny. If some of these have already been retained we charge the
saving on their alternative weights against the remaining large steps.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

namespace Cycle

variable (c : Cycle)

variable {n t j : ℕ} {P W : Finset ℕ}

def slots (n j : ℕ) := (range (n*c.N)).filter (fun i => c.index i = j)

lemma slot_count (n : ℕ) (hj : j < c.N) : (c.slots n j).card = n := by
  have he := c.blocks (fun i => if i = j then (1:ℝ) else 0) n
  simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at he
  rw [filter_eq' _ _,ite_eq_left (mem_range.mpr hj),card_singleton,Nat.cast_one,mul_one] at he
  exact_mod_cast he

lemma take_cap (n : ℕ) (P : Finset ℕ) :
    (c.h:ℝ)*c.take n P ≤ (P.card:ℝ) + ((c.h:ℝ)-1)*n := by
  let R := range (n*c.N)
  have hi (i : ℕ) : c.h*c.gain i ≤ 1 + (if i = c.L+1 then (c.h:ℝ)-1 else 0) := by
    unfold gain
    split
    next he =>
      rw [ite_eq_right (by omega),add_zero,← le_div_iff₀' c.hpos]
      exact c.ramp he
    split
    · linarith
    have h := c.ramp (Nat.zero_le _)
    rw [pow_zero,one_mul] at h
    rw [add_zero,← le_div_iff₀' c.hpos]
    exact h
  have he := sum_le_sum (s:=R ∩ P) (fun i _ => hi (c.index i))
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← sum_filter,sum_const,
    nsmul_eq_mul] at he
  apply he.trans
  refine add_le_add (by exact_mod_cast card_le_card (inter_subset_right (s₁:=R) (s₂:=P))) ?_
  have hs : ((R ∩ P).filter (fun i => c.index i = c.L+1)) ⊆ c.slots n (c.L+1) :=
    filter_subset_filter _ inter_subset_left
  have hh := card_le_card hs
  rw [c.slot_count n (by unfold N; omega)] at hh
  rw [mul_comm ((c.h:ℝ)-1)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (by linarith only [c.hlo])

lemma reserve (ht : t ≤ n) (hh : t ≤ (c.large n P).card) :
    ∃ W ⊆ c.large n P, W.card = t ∧
      ∃ J ⊆ c.slots n (c.L+2), J ⊆ P ∪ W ∧ J.card = t := by
  let S := c.slots n (c.L+2)
  have hs : S.card = n := c.slot_count n (by unfold N; omega)
  have hp : S \ P ⊆ c.large n P := by
    intro i hi
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨ha,hb⟩,by omega⟩
  rcases le_total t (S \ P).card with h|h
  · obtain ⟨W,hw,hc⟩ := exists_subset_card_eq h
    exact ⟨W,hw.trans hp,hc,W,hw.trans sdiff_subset,subset_union_right,hc⟩
  obtain ⟨W,hu,hw,hc⟩ := exists_subsuperset_card_eq hp h hh
  obtain ⟨J,hj,hj'⟩ := exists_subset_card_eq (show t ≤ S.card by rwa [hs])
  refine ⟨W,hw,hc,J,hj,?_,hj'⟩
  intro i hi
  by_cases he : i ∈ P
  · exact mem_union_left _ he
  exact mem_union_right _ (hu (mem_sdiff.mpr ⟨hj hi,he⟩))

lemma reserve_mass (ht : t ≤ n) (hh : t ≤ (c.large n P).card) :
    ∃ W ⊆ c.large n P, W.card = t ∧
      n*(c.D+1) - (P.card:ℝ) ≤ c.rest n P W := by
  obtain ⟨W,hw,hc,J,hj,hp,ht'⟩ := c.reserve ht hh
  let R := range (n*c.N) ∩ (P ∪ W)
  have hr : J ⊆ R := subset_inter (hj.trans (filter_subset _ _)) hp
  have hf : ((R \ J).card:ℝ) ≤ P.card := by
    have ha : R.card ≤ P.card + W.card :=
      (card_le_card inter_subset_right).trans (card_union_le _ _)
    rw [card_sdiff_of_subset hr]
    exact_mod_cast (show R.card - J.card ≤ P.card by omega)
  have hs : (∑ i ∈ R \ J, c.small (c.index i)) ≤ P.card := by
    apply le_trans _ hf
    simpa using sum_le_sum (s:=R \ J) (fun i _ => c.small_le (c.index i))
  have he : (∑ i ∈ J, c.small (c.index i)) = (t:ℝ)*c.η := by
    have hn' (i) (hi : i ∈ J) : c.small (c.index i) = c.η := by
      rw [(mem_filter.mp (hj hi)).2,c.small_last]
    rw [sum_congr rfl hn',sum_const,nsmul_eq_mul,ht']
  have ha := sum_sdiff (f:=fun i => c.small (c.index i)) hr
  have hb := c.split_sum n (P ∪ W) c.small
  rw [c.small_sum,show range (n*c.N) \ (P ∪ W) = (range (n*c.N) \ P) \ W by ext; simp; tauto] at hb
  refine ⟨W,hw,hc,?_⟩
  change c.rest n P W + (∑ i ∈ R, c.small (c.index i)) = _ at hb
  linarith only [hb,ha,hs,he,
    mul_le_mul_of_nonneg_right (show (t:ℝ) ≤ n by exact_mod_cast ht) c.eta_pos.le]

end Cycle

end Factor.Scalar

end
end TwoPrimeWindows.Returns
