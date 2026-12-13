module
public import TwoPrimeWindows.FactorRounding

/-!
# Simultaneous bounds on chosen and remaining weights

Retain each mark and its successor. Extra predecessors can be
included to control both sums. A bounded final adjustment gives
a strict inequality, including equality cases in the estimates.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

namespace Weights

variable {b j m n : ℕ} {D P : Finset ℕ} {τ ρ C : ℝ}
variable (w : Weights b)

def mask (m : ℕ) (D : Finset ℕ) := w.initial m ∪ (D ∪ w.last m)

lemma entry_sub (m : ℕ) : insert m (w.marks m) ⊆ w.initial m := by
  refine insert_subset (mem_insert_self ..) fun _ hj => ?_
  exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ hj))

lemma extra_sub (hd : D ⊆ w.before m) : D ∪ w.last m ⊆ w.openSlots m :=
  union_subset (hd.trans (w.before_open _)) (w.last_open _)

lemma mask_sub (hd : D ⊆ w.before m) : w.mask m D ⊆ range (m+1) :=
  union_subset (w.initial_sub m) ((w.extra_sub hd).trans sdiff_subset)

lemma mask_count (m : ℕ) (D : Finset ℕ) :
    (w.mask m D).card ≤ 2*(w.marks m).card + 3 + D.card := by
  have h := (card_union_le _ _).trans (Nat.add_le_add (w.initial_count m)
    ((card_union_le _ _).trans (Nat.add_le_add_left (w.last_count m) D.card)))
  unfold mask
  omega

lemma mask_mass (hd : D ⊆ w.before m) :
    (∑ i ∈ w.marks m, w.value i) + w.value m + (∑ i ∈ D, w.value i) +
      (∑ i ∈ w.last m, w.value i) ≤ ∑ i ∈ w.mask m D, w.value i := by
  have hh : Disjoint (w.initial m) (D ∪ w.last m) :=
    disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp (w.extra_sub hd h₂)).2 h₁
  have he := sum_le_sum_of_subset_of_nonneg (w.entry_sub m)
    (f:=w.value) (fun i _ _ => w.nonneg i)
  rw [sum_insert (by simp)] at he
  rw [mask,sum_union hh,sum_union ((w.before_last m).mono_left hd)]
  linarith only [he]

lemma mask_outside (r : Rate w.a ρ C) (hd : D ⊆ w.before m) :
    ∑ i ∈ range (m+1) \ w.mask m D, w.nextWeight i ≤
    (∑ i ∈ w.before m, w.nextWeight i) + ρ*(∑ i ∈ w.before m, w.value i) -
      (∑ i ∈ D, w.nextWeight i) + 2 := by
  have hh := sum_sdiff (f:=w.nextWeight) (w.extra_sub hd)
  rw [sum_union ((w.before_last m).mono_left hd)] at hh
  rw [show range (m+1) \ w.mask m D = w.openSlots m \ (D ∪ w.last m)
    by ext; simp [mask,openSlots]; tauto]
  linarith only [hh,w.open_bound r.one r.two r.grows m]

def light (n : ℕ) (P : Finset ℕ) (τ : ℝ) :=
  (∀ i ∈ range n \ P, w.clean i) ∧ (∑ i ∈ range n \ P, w.nextWeight i) < τ

def heavy (n : ℕ) (P : Finset ℕ) (τ : ℝ) :=
  τ < ∑ i ∈ P ∩ range n, w.value i

lemma adjust (hτ : 10 ≤ τ) (hp : w.initial m ⊆ P) (hr : P ⊆ range (m+1))
    (hc : (P.card:ℝ) ≤ 4*τ) (hu : ∑ i ∈ range (m+1) \ P, w.nextWeight i ≤ τ + 2) :
    ∃ Q ⊆ range (m+1), P ⊆ Q ∧ Q.card ≤ P.card+25 ∧ w.light (m+1) Q τ := by
  let U := range (m+1) \ P
  have hy : ∀ i ∈ U, w.clean i := fun i hi =>
    (w.mem_openSlots.mp (mem_sdiff.mpr
      ⟨(mem_sdiff.mp hi).1,fun h => (mem_sdiff.mp hi).2 (hp h)⟩)).2
  have hh : (ends U).card ≤ 1 + P.card := by
    apply (ends_remove (show U ⊆ range (m+1) from sdiff_subset)).trans
    rw [Finset.sdiff_sdiff_eq_self hr]
    exact Nat.add_le_add (ends_range _) le_rfl
  have he : ((ends U).card:ℝ) ≤ 6*τ := by
    have h : ((ends U).card:ℝ) ≤ 1 + P.card := by exact_mod_cast hh
    linarith only [h,hτ,hc]
  obtain ⟨A,ha,hac,hlo⟩ := reduce_mass (n:=25) (f:=w.nextWeight) (τ:=τ)
    (by linarith only [hτ]) (fun j => w.nonneg _) he
    (fun j _ hj => w.twice (hy (j+1) hj)) (by change ∑ i ∈ U, _ < _; norm_num; linarith)
  refine ⟨P ∪ A,union_subset hr (ha.trans sdiff_subset),subset_union_left,
    (card_union_le ..).trans (Nat.add_le_add_left hac P.card),?_⟩
  unfold light
  rw [show range (m+1) \ (P ∪ A) = U \ A by ext; simp [U]; tauto]
  exact ⟨fun j hj => hy _ (mem_sdiff.mp hj).1,hlo⟩

lemma light_mono (h : w.light m P τ) (hn : n ≤ m) : w.light n P τ := by
  have hs : range n \ P ⊆ range m \ P := sdiff_subset_sdiff (range_mono hn) subset_rfl
  exact ⟨fun _ hi => h.1 _ (hs hi),lt_of_le_of_lt
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => w.nonneg _)) h.2⟩

lemma heavy_mono (h : w.heavy m P τ) (hn : m ≤ n) : w.heavy n P τ :=
  lt_of_lt_of_le h (sum_le_sum_of_subset_of_nonneg
    (inter_subset_inter (Subset.refl P) (range_mono hn)) (fun _ _ _ => w.nonneg _))


/-- There are at most as many runs as marks, plus one final run.
After selecting ends, five more deletions suffice for strictness. -/
lemma adjust_mask (hτ : 10 ≤ τ) (hd : D ⊆ w.before m)
    (hc : ((w.marks m).card:ℝ) ≤ τ)
    (hu : ∑ i ∈ range (m+1) \ w.mask m D, w.nextWeight i ≤ τ + 2) :
    ∃ Q ⊆ range (m+1), w.mask m D ⊆ Q ∧ Q.card ≤ (w.mask m D).card+5 ∧
      w.light (m+1) Q τ := by
  let P := w.mask m D
  let U := range (m+1) \ P
  have hy : ∀ i ∈ U, w.clean i := fun i hi =>
    (w.mem_openSlots.mp (mem_sdiff.mpr
      ⟨(mem_sdiff.mp hi).1,fun h => (mem_sdiff.mp hi).2 (mem_union_left _ h)⟩)).2
  have hh : (ends U).card ≤ (w.marks m).card+1 := by
    have hs : D ∪ w.last m ⊆ ends (w.openSlots m) :=
      union_subset (hd.trans (w.before_sub _)) sdiff_subset
    rw [show U = w.openSlots m \ (D ∪ w.last m) by ext; simp [U,P,mask,openSlots]; tauto]
    apply (ends_truncate hs).trans
    have he : w.before m ∪ w.last m = ends (w.openSlots m) :=
      union_sdiff_of_subset (w.before_sub m)
    rw [← he]
    exact (card_union_le ..).trans (Nat.add_le_add (w.before_count m) (w.last_count m))
  have he : ((ends U).card:ℝ)*2*(5/12) ≤ τ := by
    have h : ((ends U).card:ℝ) ≤ (w.marks m).card+1 := by exact_mod_cast hh
    linarith only [h,hτ,hc]
  obtain ⟨A,ha,hac,hlo⟩ := reduce_mass_step (n:=5) (f:=w.nextWeight) (τ:=τ) (s:=5/12)
    (by norm_num) (by linarith only [hτ]) (fun _ => w.nonneg _) he
    (fun j _ hj => w.twice (hy (j+1) hj)) (by
      change ∑ i ∈ U, _ < _
      change ∑ i ∈ U, _ ≤ _ at hu
      norm_num
      linarith only [hu])
  refine ⟨P ∪ A,union_subset (w.mask_sub hd) (ha.trans sdiff_subset),subset_union_left,
    (card_union_le ..).trans (Nat.add_le_add_left hac P.card),?_⟩
  unfold light
  rw [show range (m+1) \ (P ∪ A) = U \ A by ext; simp [U]; tauto]
  exact ⟨fun j hj => hy _ (mem_sdiff.mp hj).1,hlo⟩

lemma after_rounding {k : ℕ} (r : Rate w.a ρ C) (hτ : 10 ≤ τ)
    (hm : w.potential ρ m ≤ τ) (hd : w.Rounded ρ (w.before m) D k) :
    ∃ Q ⊆ range (m+1), Q.card ≤ (w.mask m D).card + 5 ∧
      w.light (m+1) Q τ ∧ w.potential ρ (m+1) ≤ ∑ i ∈ Q, w.value i := by
  let P := w.mask m D
  have hc : ((w.marks m).card:ℝ) ≤ τ :=
    (w.marks_mass m).trans ((le_add_of_nonneg_right
      (sum_nonneg (s:=w.before m) (fun j _ =>
        mul_nonneg (share_nonneg r.one (w.a j)) (w.nonneg j)))).trans hm)
  have hu : ∑ i ∈ range (m+1) \ P, w.nextWeight i ≤ τ + 2 := by
    have he := sum_congr (s₁:=w.before m) rfl fun j hj => w.share_balance ρ hj
    rw [← mul_sum,sum_add_distrib] at he
    unfold potential at hm
    linarith only [w.mask_outside r hd.sub,hd.next,he,w.before_total m,hm]
  obtain ⟨Q,hq,hpq,hqc,hlo⟩ := w.adjust_mask hτ hd.sub hc hu
  refine ⟨Q,hq,hqc,hlo,?_⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hpq (fun i _ _ => w.nonneg i))
  have he := w.potential_step r m
  unfold potential at he
  unfold potential
  linarith only [w.mask_mass hd.sub,hd.mass,he]

lemma prefix_choice (r : Rate w.a ρ C) (hτ : 10 ≤ τ) (_hb : (b:ℝ) ≤ τ) (hm : w.potential ρ m ≤ τ) :
    ∃ Q ⊆ range (m+1), (Q.card:ℝ) ≤ C*τ + b + 29 ∧
      w.light (m+1) Q τ ∧ w.potential ρ (m+1) ≤ ∑ i ∈ Q, w.value i := by
  obtain ⟨D,hd⟩ := w.round_before r m
  let P := w.mask m D
  have hc : (P.card:ℝ) ≤ C*τ + b + 4 := by
    have h : (P.card:ℝ) ≤ 2*((w.marks m).card:ℝ) + 3 + D.card :=
      by exact_mod_cast w.mask_count m D
    have h' := hd.cost
    push_cast at h'
    linarith only [h,w.price r m,h',mul_le_mul_of_nonneg_left hm (by linarith only [r.low] : 0 ≤ C)]
  obtain ⟨Q,hq,hqc,hlo,he⟩ := w.after_rounding r hτ hm hd
  refine ⟨Q,hq,?_,hlo,he⟩
  have h : (Q.card:ℝ) ≤ (P.card:ℝ) + 5 := by exact_mod_cast hqc
  linarith only [h,hc]

lemma crossing (hτ : 0 ≤ τ) (hn : 0 < n) :
    ∃ m < n, w.potential ρ m ≤ τ ∧ (m+1 = n ∨ τ < w.potential ρ (m+1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases le_or_gt (w.potential ρ n) τ with h|h
    · exact ⟨n,Nat.lt_succ_self _,h,Or.inl rfl⟩
    have hn0 : 0 < n := by
      by_contra! h'
      have hz : w.potential ρ 0 = 0 := by simp [potential,before,marks]
      rw [Nat.eq_zero_of_le_zero h',hz] at h
      exact hτ.not_gt h
    obtain ⟨m,hm,hlo,he⟩ := ih hn0
    exact ⟨m,by omega,hlo,Or.inr (he.elim (fun e => e.symm ▸ h) id)⟩

lemma prefix_mask_by {M : ℝ} (hM : 0 ≤ M) (n : ℕ) (hτ : 10 ≤ τ)
    (h : ∀ m, w.potential ρ m ≤ τ →
      ∃ Q ⊆ range (m+1), (Q.card:ℝ) ≤ M ∧
        w.light (m+1) Q τ ∧ w.potential ρ (m+1) ≤ ∑ i ∈ Q, w.value i) :
    ∃ P ⊆ range n, (P.card:ℝ) ≤ M ∧
      ∀ v ≤ n, w.light v P τ ∨ w.heavy v P τ := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · refine ⟨∅,empty_subset _,by simpa using hM,fun v hv => Or.inl ?_⟩
    simp [light,Nat.eq_zero_of_le_zero hv]
    linarith
  obtain ⟨m,hm,hu,he⟩ := w.crossing (ρ:=ρ) (by linarith only [hτ] : 0 ≤ τ) hn
  obtain ⟨P,hp,hc,hl,hw⟩ := h m hu
  refine ⟨P,hp.trans (range_mono hm),hc,fun v hv => ?_⟩
  rcases le_or_gt v (m+1) with h|h
  · exact Or.inl (w.light_mono hl h)
  refine Or.inr (w.heavy_mono (m:=m+1) ?_ h.le)
  rw [heavy,inter_eq_left.mpr hp]
  exact lt_of_lt_of_le (he.resolve_left (by omega)) hw

/-- One set works for all earlier lengths. -/
theorem prefix_mask (r : Rate w.a ρ C) (n : ℕ) (hτ : 10 ≤ τ) (hb : (b:ℝ) ≤ τ) :
    ∃ P ⊆ range n, (P.card:ℝ) ≤ C*τ + b + 29 ∧
      ∀ v ≤ n, w.light v P τ ∨ w.heavy v P τ := by
  have : 0 ≤ C := by linarith only [r.low]
  have : 0 ≤ τ := by linarith only [hτ]
  exact w.prefix_mask_by (by positivity) n hτ (fun _ => w.prefix_choice r hτ hb)

lemma extra_choice (m : ℕ) :
    ∃ D ⊆ w.before m, (D.card:ℝ) ≤ (∑ i ∈ w.before m, w.value i) + 1 ∧
      ∑ i ∈ w.before m, w.value i ≤ ∑ i ∈ D, w.nextWeight i := by
  let s := ∑ i ∈ w.before m, w.value i
  have hs : s ≤ ((w.before m).card:ℝ) := by
    simpa using sum_le_sum (s:=w.before m)
      (fun _ hi => (w.mem_openSlots.mp (w.before_open m hi)).2.2.2.le)
  obtain ⟨D,hd,hc⟩ := exists_subset_card_eq (Nat.ceil_le.mpr hs)
  refine ⟨D,hd,?_,?_⟩
  · rw [hc]
    exact (Nat.ceil_lt_add_one (sum_nonneg (fun i _ => w.nonneg i))).le
  · have hh := sum_le_sum (s:=D) (fun i hi => (w.mem_marks.mp (w.before_mark (hd hi))).2)
    rw [sum_const,nsmul_eq_mul,mul_one,hc] at hh
    exact le_trans (Nat.le_ceil _) hh

lemma fixed_choice (m : ℕ) (hτ : 10 ≤ τ) :
    ∃ P ⊆ range (m+1), (P.card:ℝ) ≤ 2*τ + 9 ∧
      (w.light (m+1) P τ ∨ w.heavy (m+1) P τ) := by
  rcases le_or_gt ((w.marks m).card:ℝ) τ with hc|hc
  case inr =>
    have h₀ : ⌊τ⌋₊ < (w.marks m).card := Nat.floor_lt (by linarith only [hτ]) |>.mpr hc
    obtain ⟨P,hp,hs⟩ := exists_subset_card_eq h₀
    have hr := hp.trans ((filter_subset ..).trans (range_mono (Nat.le_succ m)))
    refine ⟨P,hr,?_,Or.inr ?_⟩
    · rw [hs,Nat.cast_succ]
      linarith only [Nat.floor_le (show 0 ≤ τ by linarith),hτ]
    · rw [heavy,inter_eq_left.mpr hr]
      have hh := sum_le_sum (s:=P) (fun _ hi => (w.mem_marks.mp (hp hi)).2)
      rw [sum_const,nsmul_eq_mul,mul_one,hs,Nat.cast_succ] at hh
      exact lt_of_lt_of_le (Nat.lt_floor_add_one _) hh
  rcases le_or_gt ((∑ i ∈ w.marks m, w.value i) + ∑ i ∈ w.before m, w.value i) τ with hw|hw
  case inr =>
    have hr : w.marks m ∪ w.before m ⊆ range (m+1) :=
      union_subset ((filter_subset ..).trans (range_mono (Nat.le_succ _)))
        ((w.before_open m).trans sdiff_subset)
    refine ⟨_,hr,?_,Or.inr ?_⟩
    · have hh := (card_union_le ..).trans (Nat.add_le_add_left (w.before_count m)
        (w.marks m).card)
      have h : ((w.marks m ∪ w.before m).card:ℝ) ≤
          ((w.marks m).card:ℝ) + (w.marks m).card := by exact_mod_cast hh
      linarith only [h,hc]
    · have hh : Disjoint (w.marks m) (w.before m) :=
        disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp (w.before_open m h₂)).2
          (w.entry_sub m (mem_insert_of_mem h₁))
      rwa [heavy,inter_eq_left.mpr hr,sum_union hh]
  obtain ⟨D,hd,hc',hm⟩ := w.extra_choice m
  let P := w.mask m D
  have hu : (P.card:ℝ) ≤ 2*τ+4 := by
    have h : (P.card:ℝ) ≤ 2*((w.marks m).card:ℝ) + 3 + D.card :=
      by exact_mod_cast w.mask_count m D
    linarith only [h,hc',w.marks_mass m,hc,hw]
  have hx : ∑ i ∈ range (m+1) \ P, w.nextWeight i ≤ τ + 2 := by
    linarith only [w.mask_outside (universal w.a w.lo) hd,hm,w.before_total m,hw]
  obtain ⟨Q,hq,_,hqc,hlo⟩ := w.adjust_mask hτ hd hc hx
  refine ⟨Q,hq,?_,Or.inl hlo⟩
  have h : (Q.card:ℝ) ≤ (P.card:ℝ) + 5 := by exact_mod_cast hqc
  linarith only [h,hu]

theorem fixed_mask_tight (n : ℕ) (hτ : 10 ≤ τ) :
    ∃ P ⊆ range n, (P.card:ℝ) ≤ 2*τ + 9 ∧ (w.light n P τ ∨ w.heavy n P τ) := by
  cases n with
  | zero =>
    refine ⟨∅,empty_subset _,by simp; linarith,Or.inl ?_⟩
    simp [light]
    linarith
  | succ m => exact w.fixed_choice m hτ

theorem fixed_mask (n : ℕ) (hτ : 10 ≤ τ) :
    ∃ P ⊆ range n, (P.card:ℝ) ≤ 2*τ + 29 ∧ (w.light n P τ ∨ w.heavy n P τ) := by
  obtain ⟨P,hp,hc,hu⟩ := w.fixed_mask_tight n hτ
  exact ⟨P,hp,by linarith only [hc],hu⟩

end Weights

end Factor.Scalar

end
end TwoPrimeWindows.Returns
