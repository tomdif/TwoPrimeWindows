module
public import TwoPrimeWindows.TreeCost

/-!
# The cube root is attained in this construction

The matching bound here is for the schedules of TreeSchedule.
The open optimization problem ranges over all recognizing sets.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Tree

open Finset
variable {s i X k : ℕ}

namespace Schedule

variable (S : Schedule s)

lemma count_add (hi : S.cut i ≤ X) :
    Cost.count S.moduli (S.cut i) + queries (S.tests i) X ≤ Cost.count S.moduli X :=
  S.series.count_add hi

lemma count_full (i : ℕ) :
    Cost.count S.moduli (S.cut i) + (S.tests i).card ≤
      Cost.count S.moduli (S.cut (i+1)) := S.series.count_full i

lemma cut_upper (hs : 3 ≤ s) (i : ℕ) : S.cut i ≤ s^(64*s*(2^i)^3) := by
  have hs' : 0 < s := by omega
  induction i with
  | zero =>
    rw [S.start]
    exact Nat.pow_le_pow_right hs' (by norm_num; omega)
  | succ i ih =>
    apply ((S.stage i).route.upper hs').trans
    apply (Nat.mul_le_mul_left _ ih).trans
    rw [← pow_add]
    apply Nat.pow_le_pow_right hs'
    rw [show 32*s*(2^(i+1))^3=256*(s*(2^i)^3) by ring,
      show 64*s*(2^(i+1))^3=512*(s*(2^i)^3) by ring,Nat.mul_assoc 64]
    omega

lemma routes (i : ℕ) :
    ∃ l ≥ 2^i, ∃ n, Route s (S.cut i) (S.cut (i+1)) n l (S.tests i) :=
  ⟨0+(i+1+1)+(6+2^(i+1)),by rw [pow_succ]; omega,_,(S.stage i).route⟩

lemma cut_gain (hs : 3 ≤ s) (i : ℕ) :
    ∃ k ≥ 2^i, s^k*S.cut i ≤ (s-1)^k*s^(Cost.count S.moduli (S.cut i)+8) :=
  S.series.cut_gain hs S.start S.routes i

theorem lower (hs : 3 ≤ s) (hx : s^8 ≤ X) :
    ∃ k : ℕ, X < s^(512*s*k^3) ∧ s^k*X ≤ (s-1)^k*s^(Cost.count S.moduli X+9) := by
  have hs' : 0 < s := by omega
  obtain ⟨i,hi,ht⟩ := S.locate (by rw [S.start]; exact hx : S.cut 0 ≤ X)
  obtain ⟨k,hki,hk⟩ := S.series.lower_at hs S.start S.routes hi ht
  refine ⟨k,?_,hk⟩
  apply (ht.trans_le (S.cut_upper hs (i+1))).trans_le
  apply Nat.pow_le_pow_right hs'
  rw [show 64*s*(2^(i+1))^3=512*s*(2^i)^3 by ring]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hki _)

end Schedule

/-- Both bounds hold simultaneously at every cutoff for the same set.
In particular the exact order of the surplus of this set is the cube
root of the logarithm. -/
theorem cube_root_two_sided (hs : 3 ≤ s) :
    ∃ Q : Set ℕ, (∀ q ∈ Q, 0 < q) ∧ Cofinal Q ∧
      (∀ x : Profile, EventuallyOutside s Q x ↔ ∃ a, x.ordinary a) ∧
      (∀ X : ℕ, 0 < X → ∀ k : ℕ, X < s^(k^3) →
        s^(Cost.count Q X) ≤ s^(128*s*k)*X) ∧
      ∀ X : ℕ, s^8 ≤ X → ∃ k : ℕ,
        X < s^(512*s*k^3) ∧ s^k*X ≤ (s-1)^k*s^(Cost.count Q X+9) := by
  obtain ⟨S⟩ := exists_schedule hs
  exact ⟨S.moduli,S.positive,S.cofinal,S.recognition hs,
    fun _ hx _ hk => S.price hs hx hk,fun _ hx => S.lower hs hx⟩

end LocalTransfer.Dyadic.Profile.Tree
