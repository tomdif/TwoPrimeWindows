module
public import TwoPrimeWindows.TreeSchedule
public import TwoPrimeWindows.CostSelection

/-!
# The cube root bound at every integer cutoff

All logarithms and roots in the upper bound are expressed by powers.
One can take k = 1 + floor (log base s of X)^(1/3).
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Tree

open Finset
variable {s i q X k : ℕ}
namespace Schedule

variable (S : Schedule s)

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

lemma prefix_budget (hs : 0 < s) (i : ℕ) :
    Budget s (S.cut 0) (S.cut (i+1)) (64*s*2^(i+1)) (S.batchThrough i) := by
  induction i with
  | zero =>
    exact (S.stage 0).price.weaken hs (by norm_num; omega)
  | succ i ih =>
    have h := S.stage (i+1)
    exact (ih.append h.price hs h.toSegment).weaken hs (by
      rw [pow_succ _ (i+1)]
      exact le_of_eq (by ring))

lemma locate (h : S.cut 0 ≤ X) : ∃ i, S.cut i ≤ X ∧ X < S.cut (i+1) := by
  have he : ∃ i, X < S.cut (i+1) := ⟨X,S.increasing.id_le (X+1)⟩
  refine ⟨Nat.find he,?_,Nat.find_spec he⟩
  cases eq : Nat.find he with
  | zero => exact h
  | succ i => exact le_of_not_gt (Nat.find_min he (show i < Nat.find he by omega))

lemma floor_bound (hs : 0 < s) (i : ℕ) : s^((2^i)^3) ≤ S.cut i := by
  cases i with
  | zero => rw [S.start]; exact Nat.pow_le_pow_right hs (by norm_num)
  | succ i => exact (S.stage i).growth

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

theorem price (hs : 3 ≤ s) (hx : 0 < X) (hk : X < s^(k^3)) :
    s^(Cost.count S.moduli X) ≤ s^(128*s*k)*X := by
  have hs' : 0 < s := by omega
  rcases lt_or_ge X (S.cut 0) with h|h
  · rw [S.count_before h,pow_zero]
    exact Nat.mul_pos (Nat.pow_pos hs') hx
  obtain ⟨i,hi,ht⟩ := S.locate h
  have hki : 2^i < k := by
    by_contra! hn
    have hw := Nat.pow_le_pow_right hs' (Nat.pow_le_pow_left hn 3)
    exact (not_le.mpr hk) (hw.trans ((S.floor_bound hs' i).trans hi))
  have hcost : 1 + 64*s*2^(i+1) ≤ 128*s*k := by
    have hc := Nat.mul_le_mul_left (128*s) (show 2^i+1 ≤ k from hki)
    rw [Nat.mul_add,Nat.mul_one] at hc
    rw [show 64*s*2^(i+1)=128*s*2^i by ring]
    omega
  have hp := S.prefix_budget hs' i X h
  rw [min_eq_right ht.le] at hp
  calc
    _ ≤ s^(1+queries (S.batchThrough i) X) := Nat.pow_le_pow_right hs' (S.count_inside ht)
    _ ≤ s^(1+queries (S.batchThrough i) X)*S.cut 0 :=
      Nat.le_mul_of_pos_right _ (S.stage 0).start
    _ ≤ s^(1+64*s*2^(i+1))*X := by
      rw [pow_add,pow_add _ 1 (64*s*2^(i+1)),Nat.mul_assoc,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ hp
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hs' hcost)

end Schedule

/-- A single set of positive moduli recognizes all ordinary signed integers
by eventual avoidance, with at most a cube root of the logarithm in surplus. -/
theorem cube_root_schedule (hs : 3 ≤ s) :
    ∃ Q : Set ℕ, (∀ q ∈ Q, 0 < q) ∧ Cofinal Q ∧
      (∀ x : Profile, EventuallyOutside s Q x ↔ ∃ a, x.ordinary a) ∧
      ∀ X : ℕ, 0 < X → ∀ k : ℕ, X < s^(k^3) →
        s^(Cost.count Q X) ≤ s^(128*s*k)*X := by
  obtain ⟨S⟩ := exists_schedule hs
  exact ⟨S.moduli,S.positive,S.cofinal,S.recognition hs,fun _ hx _ hk => S.price hs hx hk⟩

end LocalTransfer.Dyadic.Profile.Tree
