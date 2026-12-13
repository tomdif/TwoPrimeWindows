module
public import TwoPrimeWindows.TreeSchedule
public import TwoPrimeWindows.CostSelection

/-!
# Uniform counting laws for successive finite lists

These lemmas apply to the two schedule constructions. Stage costs
are bounded by a geometric sequence. The count at an arbitrary
cutoff includes only a prefix of the last list.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Tree.Series

open Finset
variable {s i q X k b c : ℕ} (S : Series s)

def batchThrough : ℕ → Finset ℕ
  | 0 => S.tests 0
  | i+1 => batchThrough i ∪ S.tests (i+1)

lemma in_prefix {j : ℕ} (he : j ≤ i) (h : q ∈ S.tests j) : q ∈ S.batchThrough i := by
  induction i,he using Nat.le_induction with
  | base =>
    cases j with
    | zero => exact h
    | succ j => exact mem_union_right _ h
  | succ i _ ih => exact mem_union_left _ ih

lemma locate (h : S.cut 0 ≤ X) : ∃ i, S.cut i ≤ X ∧ X < S.cut (i+1) := by
  have he : ∃ i, X < S.cut (i+1) := ⟨X,S.increasing.id_le (X+1)⟩
  refine ⟨Nat.find he,?_,Nat.find_spec he⟩
  cases eq : Nat.find he with
  | zero => exact h
  | succ i => exact le_of_not_gt (Nat.find_min he (show i < Nat.find he by omega))

lemma count_inside (h : X < S.cut (i+1)) :
    Cost.count S.moduli X ≤ 1 + queries (S.batchThrough i) X := by
  have hsub : Cost.through S.moduli X ⊆
      insert (S.cut 0) ((S.batchThrough i).filter fun q => q ≤ X) := by
    intro q hq
    obtain ⟨hq,hl⟩ := Cost.mem_through.mp hq
    rcases hq with he|⟨j,hj⟩
    · exact mem_insert.mpr (.inl he)
    · have he : j ≤ i := by
        by_contra! hn
        have hw := S.increasing.monotone (show i+1 ≤ j from hn)
        have hp := (S.test_bounds hj).1
        omega
      exact mem_insert.mpr (.inr (mem_filter.mpr ⟨S.in_prefix he hj,hl⟩))
  rw [Nat.add_comm]
  exact (card_le_card hsub).trans (card_insert_le ..)

lemma count_before (h : X < S.cut 0) : Cost.count S.moduli X = 0 := by
  unfold Cost.count
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  intro q hq
  obtain ⟨hq,hl⟩ := Cost.mem_through.mp hq
  rcases hq with he|⟨j,hj⟩
  · omega
  · have hw := S.increasing.monotone (Nat.zero_le j)
    have hp := (S.test_bounds hj).1
    omega

lemma count_add (hi : S.cut i ≤ X) :
    Cost.count S.moduli (S.cut i) + queries (S.tests i) X ≤ Cost.count S.moduli X := by
  let A := Cost.through S.moduli (S.cut i)
  let B := (S.tests i).filter fun q => q ≤ X
  have hd : Disjoint A B := by
    rw [disjoint_left]
    intro q hq hm
    exact (not_le.mpr (S.test_bounds (mem_filter.mp hm).1).1) (Cost.mem_through.mp hq).2
  have hsub : A ∪ B ⊆ Cost.through S.moduli X := by
    intro q hq
    apply Cost.mem_through.mpr
    rcases mem_union.mp hq with h|h
    · obtain ⟨h,he⟩ := Cost.mem_through.mp h
      exact ⟨h,he.trans hi⟩
    · obtain ⟨h,he⟩ := mem_filter.mp h
      exact ⟨.inr ⟨i,h⟩,he⟩
  have h := card_le_card hsub
  rw [card_union_of_disjoint hd] at h
  exact h

lemma count_full (i : ℕ) :
    Cost.count S.moduli (S.cut i) + (S.tests i).card ≤
      Cost.count S.moduli (S.cut (i+1)) := by
  have h := S.count_add (S.segment i).lt.le
  have he : ((S.tests i).filter fun q => q ≤ S.cut (i+1)) = S.tests i :=
    filter_true_of_mem (fun q hq => (S.test_bounds hq).2.1)
  unfold queries at h
  rwa [he] at h

lemma prefix_budget (hs : 0 < s)
    (hb : ∀ i, Budget s (S.cut i) (S.cut (i+1)) (c*2^i) (S.tests i)) (i : ℕ) :
    Budget s (S.cut 0) (S.cut (i+1)) (c*2^(i+1)) (S.batchThrough i) := by
  induction i with
  | zero => exact (hb 0).weaken hs (by norm_num; omega)
  | succ i ih =>
    exact (ih.append (hb (i+1)) hs (S.segment (i+1))).weaken hs (by
      rw [pow_succ _ (i+1)]
      exact le_of_eq (by ring))

theorem price_at (hs' : 0 < s)
    (hb : ∀ i, Budget s (S.cut i) (S.cut (i+1)) (c*2^i) (S.tests i))
    (h : S.cut 0 ≤ X) (ht : X < S.cut (i+1)) (hcost : 1+c*2^(i+1) ≤ k) :
    s^(Cost.count S.moduli X) ≤ s^k*X := by
  have hp := S.prefix_budget hs' hb i X h
  rw [min_eq_right ht.le] at hp
  calc
    _ ≤ s^(1+queries (S.batchThrough i) X) := Nat.pow_le_pow_right hs' (S.count_inside ht)
    _ ≤ s^(1+queries (S.batchThrough i) X)*S.cut 0 :=
      Nat.le_mul_of_pos_right _ (S.segment 0).start
    _ ≤ s^(1+c*2^(i+1))*X := by
      rw [pow_add,pow_add _ 1 (c*2^(i+1)),Nat.mul_assoc,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ hp
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hs' hcost)

lemma cut_gain (hs : 3 ≤ s) (hstart : S.cut 0 = s^b)
    (hr : ∀ i, ∃ l ≥ 2^i, ∃ n, Route s (S.cut i) (S.cut (i+1)) n l (S.tests i)) (i : ℕ) :
    ∃ k ≥ 2^i, s^k*S.cut i ≤ (s-1)^k*s^(Cost.count S.moduli (S.cut i)+b) := by
  have hs' : 0 < s := by omega
  induction i with
  | zero =>
    refine ⟨1,by decide,?_⟩
    have hc : 0 < Cost.count S.moduli (S.cut 0) :=
      card_pos.mpr ⟨S.cut 0,Cost.mem_through.mpr ⟨.inl rfl,le_rfl⟩⟩
    rw [pow_add _ (Cost.count _ _) b]
    rw [hstart] at hc ⊢
    have hw := Nat.pow_le_pow_right hs' (show 1 ≤ Cost.count S.moduli (s^b) from hc)
    exact (Nat.mul_le_mul_right _ hw).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  | succ i ih =>
    obtain ⟨k,hk₀,hk⟩ := ih
    obtain ⟨l,hl,_,h⟩ := hr i
    have hg : s^l*S.cut (i+1) ≤ (s-1)^l*(s^(S.tests i).card*S.cut i) :=
      h.gain hs'
    refine ⟨k+l,by rw [pow_succ]; omega,?_⟩
    calc
      _ = s^k*(s^l*S.cut (i+1)) := by rw [pow_add,Nat.mul_assoc]
      _ ≤ s^k*((s-1)^l*(s^(S.tests i).card*S.cut i)) := Nat.mul_le_mul_left _ hg
      _ = (s-1)^l*s^(S.tests i).card*(s^k*S.cut i) := by ring
      _ ≤ (s-1)^l*s^(S.tests i).card*((s-1)^k*s^(Cost.count S.moduli (S.cut i)+b)) :=
        Nat.mul_le_mul_left _ hk
      _ = (s-1)^(k+l)*s^(Cost.count S.moduli (S.cut i)+(S.tests i).card+b) := by
        simp only [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs'
        (Nat.add_le_add_right (S.count_full i) _))

theorem lower_at (hs : 3 ≤ s) (hstart : S.cut 0 = s^b)
    (hr : ∀ i, ∃ l ≥ 2^i, ∃ n, Route s (S.cut i) (S.cut (i+1)) n l (S.tests i))
    (hi : S.cut i ≤ X) (ht : X < S.cut (i+1)) :
    ∃ k ≥ 2^i, s^k*X ≤ (s-1)^k*s^(Cost.count S.moduli X+(b+1)) := by
  have hs' : 0 < s := by omega
  obtain ⟨k,hki,hk⟩ := S.cut_gain hs hstart hr i
  refine ⟨k,hki,?_⟩
  obtain ⟨_,_,_,h⟩ := hr i
  have hp := h.partial_bound hs' ht.le
  let m := queries (S.tests i) X
  calc
    _ ≤ s^k*(s^(m+1)*S.cut i) := Nat.mul_le_mul_left _ hp
    _ = s^(m+1)*(s^k*S.cut i) := by ring
    _ ≤ s^(m+1)*((s-1)^k*s^(Cost.count S.moduli (S.cut i)+b)) :=
      Nat.mul_le_mul_left _ hk
    _ = (s-1)^k*s^(Cost.count S.moduli (S.cut i)+m+(b+1)) := by
      simp only [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs'
      (Nat.add_le_add_right (S.count_add hi) _))

end LocalTransfer.Dyadic.Profile.Tree.Series
