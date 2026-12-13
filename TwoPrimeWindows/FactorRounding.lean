module
public import TwoPrimeWindows.FactorWeights

/-!
# Rounding predecessor choices

Within each group of equal multipliers use the heaviest positions.
Rounding up pays at most one extra position per group. One sum
controls selected weight and the other controls remaining weight.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

variable {b j m : ℕ} {U D H : Finset ℕ}

lemma heaviest (f : ℕ → ℝ) (k : ℕ) (hk : k ≤ U.card) :
    ∃ A ⊆ U, A.card = k ∧ (k:ℝ)*(∑ i ∈ U, f i) ≤ U.card*∑ i ∈ A, f i := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases eq_or_lt_of_le hk with h|h
    · exact ⟨U,subset_rfl,h.symm,by rw [h]⟩
    have hn : U.Nonempty := card_pos.mp (by omega)
    obtain ⟨j,hj,hmin⟩ := U.exists_min_image f hn
    have he := card_erase_add_one hj
    have ha := sum_le_sum hmin
    rw [sum_const,nsmul_eq_mul] at ha
    have hs := sum_erase_add U f hj
    obtain ⟨A,hu,hc,hr⟩ := ih (U.erase j) (erase_ssubset hj) (by omega)
    refine ⟨A,hu.trans (erase_subset ..),hc,?_⟩
    by_cases hk0 : k = 0
    · simp [hk0,card_eq_zero.mp (hc.trans hk0)]
    have hm : (0:ℝ) < (U.erase j).card := by exact_mod_cast (show 0 < (U.erase j).card by omega)
    have he' : ((U.erase j).card:ℝ)+1 = U.card := by exact_mod_cast he
    have hsub : ((U.erase j).card:ℝ)*(∑ i ∈ U, f i) ≤ U.card*∑ i ∈ U.erase j, f i := by
      rw [← he'] at ha ⊢
      rw [← hs] at ha ⊢
      linarith only [ha]
    apply le_of_mul_le_mul_left _ hm
    linarith only [mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg k),
      mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg U.card)]

lemma round_up (U : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (t : ℝ) (hl : 0 ≤ t) (hu : t ≤ 1) :
    ∃ A ⊆ U, (A.card:ℝ) ≤ t*U.card+1 ∧ t*(∑ i ∈ U, f i) ≤ ∑ i ∈ A, f i := by
  by_cases he : U = ∅
  · exact ⟨∅,empty_subset _,by simp [he],by simp [he]⟩
  have hp : 0 < (U.card:ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr he)
  have hk := Nat.ceil_le.mpr (mul_le_of_le_one_left hp.le hu)
  obtain ⟨A,ha,hc,h⟩ := heaviest f _ hk
  refine ⟨A,ha,?_,?_⟩
  · rw [hc]
    exact (Nat.ceil_lt_add_one (mul_nonneg hl hp.le)).le
  have hh := mul_le_mul_of_nonneg_right (Nat.le_ceil (t*U.card))
    (sum_nonneg (s:=U) (fun i _ => hf i))
  apply le_of_mul_le_mul_left _ hp
  linarith only [hh,h]

namespace Weights

variable (w : Weights b)

/-- Fraction of the predecessors to take at multiplier h. -/
def share (ρ : ℝ) (h : ℕ) : ℝ := ρ/((h:ℝ)+1)

/-- The geometric sum factor ρ and a price per unit of weight.
Only the multipliers used by this orbit must satisfy the bounds. -/
structure Rate (a : ℕ → ℕ) (ρ C : ℝ) : Prop where
  one : 1 ≤ ρ
  two : ρ ≤ 2
  low : 2 ≤ C
  high : C ≤ 5/2
  grows : ∀ j, ρ ≤ (ρ-1)*(a j:ℝ)
  charge : ∀ j, share ρ (a j)*(a j:ℝ) ≤
    (C-2)*(a j:ℝ) + C*share ρ (a j)

variable {ρ C : ℝ}

lemma share_nonneg (hρ : 1 ≤ ρ) (h : ℕ) : 0 ≤ share ρ h :=
  div_nonneg (zero_le_one.trans hρ) (by positivity)

lemma share_le (hρ : ρ ≤ 2) {h : ℕ} (hh : 2 ≤ h) : share ρ h ≤ 1 := by
  apply (div_le_one (by positivity : (0:ℝ) < (h:ℝ)+1)).mpr
  linarith only [hρ,show (2:ℝ) ≤ h by exact_mod_cast hh]

structure Rounded (ρ : ℝ) (U D : Finset ℕ) (k : ℕ) : Prop where
  sub : D ⊆ U
  cost : (D.card:ℝ) ≤ (∑ j ∈ U, share ρ (w.a j)) + k
  mass : (∑ j ∈ U, share ρ (w.a j)*w.value j) ≤ ∑ j ∈ D, w.value j
  next : (∑ j ∈ U, share ρ (w.a j)*w.nextWeight j) ≤ ∑ j ∈ D, w.nextWeight j

lemma one_group (hp : Rate w.a ρ C) {h : ℕ} (hh : 2 ≤ h) (hu : ∀ j ∈ U, w.clean j)
    (he : ∀ j ∈ U, w.a j = h) : ∃ D, w.Rounded ρ U D 1 := by
  obtain ⟨D,hd,hc,hm⟩ := round_up U w.value w.nonneg (share ρ h)
    (share_nonneg hp.one _) (share_le hp.two hh)
  refine ⟨D,hd,?_,?_,?_⟩
  · rw [sum_congr rfl (g:=fun _ => share ρ h) (fun j hj => by rw [he j hj]),
      sum_const,nsmul_eq_mul,mul_comm,Nat.cast_one]
    exact hc
  · rw [sum_congr rfl (g:=fun j => share ρ h*w.value j) (fun j hj => by rw [he j hj]),
      ← mul_sum]
    exact hm
  · have h₁ (j : ℕ) (hj : j ∈ U) :
        share ρ (w.a j)*w.nextWeight j = (h:ℝ)*(share ρ h*w.value j) := by
      rw [w.grows (hu j hj),he j hj]
      ring
    have h₂ (j : ℕ) (hj : j ∈ D) : w.nextWeight j = (h:ℝ)*w.value j := by
      rw [w.grows (hu j (hd hj)),he j (hd hj)]
    rw [sum_congr rfl h₁,sum_congr rfl h₂,← mul_sum,← mul_sum,← mul_sum]
    exact mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg h)

lemma combine {U' D' : Finset ℕ} {k l : ℕ} (h : w.Rounded ρ U D k)
    (h' : w.Rounded ρ U' D' l) (hu : Disjoint U U') :
    w.Rounded ρ (U ∪ U') (D ∪ D') (k+l) := by
  have hd := hu.mono h.sub h'.sub
  refine ⟨union_subset_union h.sub h'.sub,?_,?_,?_⟩
  · rw [card_union_of_disjoint hd,sum_union hu,Nat.cast_add,Nat.cast_add]
    linarith only [h.cost,h'.cost]
  · rw [sum_union hu,sum_union hd]
    exact add_le_add h.mass h'.mass
  · rw [sum_union hu,sum_union hd]
    exact add_le_add h.next h'.next

lemma round_groups (hp : Rate w.a ρ C) (hu : ∀ j ∈ U, w.clean j) (hh : ∀ h ∈ H, 2 ≤ h)
    (ha : ∀ j ∈ U, w.a j ∈ H) : ∃ D, w.Rounded ρ U D H.card := by
  classical
  induction H using Finset.induction_on generalizing U with
  | empty =>
    have he : U = ∅ := eq_empty_of_forall_notMem fun j hj => notMem_empty _ (ha j hj)
    subst U
    exact ⟨∅,subset_rfl,by simp,by simp,by simp⟩
  | @insert h H hn ih =>
    let S := U.filter fun j => w.a j = h
    let T := U.filter fun j => ¬w.a j = h
    have hs : S ⊆ U := filter_subset ..
    have ht : T ⊆ U := filter_subset ..
    obtain ⟨D,hd⟩ := w.one_group hp (U:=S) (hh h (mem_insert_self ..))
      (fun j hj => hu j (hs hj)) (fun _ hj => (mem_filter.mp hj).2)
    obtain ⟨E,he⟩ := ih (U:=T) (fun j hj => hu j (ht hj))
      (fun i hi => hh _ (mem_insert_of_mem hi))
      (fun j hj => (mem_insert.mp (ha j (ht hj))).resolve_left (mem_filter.mp hj).2)
    have hdis : Disjoint S T :=
      disjoint_left.mpr fun _ h₁ h₂ => (mem_filter.mp h₂).2 (mem_filter.mp h₁).2
    have hst := w.combine hd he hdis
    rw [show S ∪ T = U from filter_union_filter_not_eq _ _,Nat.add_comm] at hst
    rw [card_insert_of_notMem hn]
    exact ⟨D ∪ E,hst⟩

lemma round_before (hp : Rate w.a ρ C) (m : ℕ) : ∃ D, w.Rounded ρ (w.before m) D (b+1) := by
  let H := (range (b+1)).filter fun h => 2 ≤ h
  obtain ⟨D,hd⟩ := w.round_groups hp (H:=H) (U:=w.before m)
    (fun _ hj => (w.mem_openSlots.mp (w.before_open m hj)).2)
    (fun _ hi => (mem_filter.mp hi).2)
    (fun j _ => mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (w.hi j)),w.lo j⟩)
  have hs : H.card ≤ b+1 := (card_le_card (filter_subset ..)).trans (card_range _).le
  exact ⟨D,hd.sub,hd.cost.trans (add_le_add le_rfl (by exact_mod_cast hs)),hd.mass,hd.next⟩

/-- The integer restriction matters here. Equality holds at h=5. -/
lemma polynomial (h : ℕ) : 0 ≤ ((h:ℝ)-5)*(3*h-14) := by
  rcases le_or_gt h 4 with hh|hh
  · have : (h:ℝ) ≤ 4 := by exact_mod_cast hh
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have : (5:ℝ) ≤ h := by exact_mod_cast (show 5 ≤ h by omega)
  exact mul_nonneg (by linarith) (by linarith)

theorem universal (a : ℕ → ℕ) (ha : ∀ j, 2 ≤ a j) : Rate a 2 (35/16) := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,?_,?_⟩
  · intro j
    norm_num
    exact ha j
  intro j
  unfold share
  field_simp
  linarith only [polynomial (a j)]

lemma share_cost (h : Rate w.a ρ C) (hj : j ∈ w.before m) :
    share ρ (w.a j) ≤ (C-2)*w.nextWeight j + C*(share ρ (w.a j)*w.value j) := by
  have he := w.grows (w.mem_openSlots.mp (w.before_open m hj)).2
  have hh : 1 ≤ w.nextWeight j := (w.mem_marks.mp (w.before_mark hj)).2
  refine (le_mul_of_one_le_right (share_nonneg h.one _) hh).trans ?_
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right (h.charge j) (w.nonneg j)]

lemma share_balance (ρ : ℝ) (hj : j ∈ w.before m) :
    ρ*w.value j = share ρ (w.a j)*w.value j + share ρ (w.a j)*w.nextWeight j := by
  rw [w.grows (w.mem_openSlots.mp (w.before_open m hj)).2]
  unfold share
  field_simp
  ring

def potential (ρ : ℝ) (m : ℕ) :=
  (∑ j ∈ w.marks m, w.value j) + ∑ j ∈ w.before m, share ρ (w.a j)*w.value j

lemma marks_mass (m : ℕ) :
    ((w.marks m).card:ℝ) ≤ ∑ j ∈ w.marks m, w.value j := by
  simpa using sum_le_sum (s:=w.marks m) (fun j hj => (w.mem_marks.mp hj).2)

lemma price (h : Rate w.a ρ C) (m : ℕ) :
    2*((w.marks m).card:ℝ) + (∑ j ∈ w.before m, share ρ (w.a j)) ≤
      C*w.potential ρ m := by
  have hh := sum_le_sum (s:=w.before m) fun _ hj => w.share_cost h hj
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hh
  unfold potential
  linarith only [hh,mul_le_mul_of_nonneg_left (w.before_total m) (sub_nonneg.mpr h.low),
    w.marks_mass m]

lemma potential_step (h : Rate w.a ρ C) (m : ℕ) :
    w.potential ρ (m+1) ≤ w.potential ρ m + w.value m + ∑ j ∈ w.last m, w.value j := by
  have hs : w.marks (m+1) ⊆ insert m (w.marks m) := by
    intro j hj
    rw [w.mem_marks] at hj
    rw [mem_insert,w.mem_marks]
    exact (eq_or_lt_of_le (Nat.le_of_lt_succ hj.1)).imp_right (fun h => ⟨h,hj.2⟩)
  have h₁ := sum_le_sum_of_subset_of_nonneg hs (f:=w.value) (fun _ _ _ => w.nonneg _)
  rw [sum_insert (by simp)] at h₁
  have hu : w.before (m+1) ⊆ w.before m ∪ w.last m := fun _ hj => w.before_step hj
  have h₂ := sum_le_sum_of_subset_of_nonneg hu (f:=fun j => share ρ (w.a j)*w.value j)
    (fun j _ _ => mul_nonneg (share_nonneg h.one _) (w.nonneg j))
  rw [sum_union (w.before_last m)] at h₂
  have h₃ := sum_le_sum (s:=w.last m) (fun j _ =>
    mul_le_of_le_one_left (w.nonneg j) (share_le h.two (w.lo j)))
  unfold potential
  linarith only [h₁,h₂,h₃]

end Weights

end Factor.Scalar

end
end TwoPrimeWindows.Returns
