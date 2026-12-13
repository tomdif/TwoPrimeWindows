module
public import TwoPrimeWindows.SeriesCost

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

def batchThrough := S.series.batchThrough

lemma in_prefix {j : ℕ} (he : j ≤ i) (h : q ∈ S.tests j) : q ∈ S.batchThrough i :=
  S.series.in_prefix he h

lemma price_lists (hs : 0 < s) (i : ℕ) :
    Budget s (S.cut i) (S.cut (i+1)) (64*s*2^i) (S.tests i) :=
  (S.stage i).price.weaken hs (le_of_eq (by ring))

lemma prefix_budget (hs : 0 < s) (i : ℕ) :
    Budget s (S.cut 0) (S.cut (i+1)) (64*s*2^(i+1)) (S.batchThrough i) :=
  S.series.prefix_budget hs (S.price_lists hs) i

lemma locate (h : S.cut 0 ≤ X) : ∃ i, S.cut i ≤ X ∧ X < S.cut (i+1) := S.series.locate h

lemma floor_bound (hs : 0 < s) (i : ℕ) : s^((2^i)^3) ≤ S.cut i := by
  cases i with
  | zero => rw [S.start]; exact Nat.pow_le_pow_right hs (by norm_num)
  | succ i => exact (S.stage i).growth

lemma count_inside (h : X < S.cut (i+1)) :
    Cost.count S.moduli X ≤ 1 + queries (S.batchThrough i) X := S.series.count_inside h

lemma count_before (h : X < S.cut 0) : Cost.count S.moduli X = 0 := S.series.count_before h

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
  exact S.series.price_at hs' (S.price_lists hs') h ht hcost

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
