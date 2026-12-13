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
  have h := S.count_add (S.stage i).lt.le
  have he : ((S.tests i).filter fun q => q ≤ S.cut (i+1)) = S.tests i :=
    filter_true_of_mem (fun q hq => (S.test_bounds hq).2.1)
  unfold queries at h
  rwa [he] at h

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

lemma cut_gain (hs : 3 ≤ s) (i : ℕ) :
    ∃ k ≥ 2^i, s^k*S.cut i ≤ (s-1)^k*s^(Cost.count S.moduli (S.cut i)+8) := by
  have hs' : 0 < s := by omega
  induction i with
  | zero =>
    refine ⟨1,by decide,?_⟩
    have hc : 0 < Cost.count S.moduli (S.cut 0) :=
      card_pos.mpr ⟨S.cut 0,Cost.mem_through.mpr ⟨.inl rfl,le_rfl⟩⟩
    rw [pow_add _ (Cost.count _ _) 8]
    rw [S.start] at hc ⊢
    have hw := Nat.pow_le_pow_right hs' (show 1 ≤ Cost.count S.moduli (s^8) from hc)
    exact (Nat.mul_le_mul_right _ hw).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  | succ i ih =>
    obtain ⟨k,_,hk⟩ := ih
    let l := 0+(i+1+1)+(6+2^(i+1))
    have hg : s^l*S.cut (i+1) ≤ (s-1)^l*(s^(S.tests i).card*S.cut i) :=
      (S.stage i).route.gain hs'
    refine ⟨k+l,by unfold l; omega,?_⟩
    calc
      _ = s^k*(s^l*S.cut (i+1)) := by rw [pow_add,Nat.mul_assoc]
      _ ≤ s^k*((s-1)^l*(s^(S.tests i).card*S.cut i)) := Nat.mul_le_mul_left _ hg
      _ = (s-1)^l*s^(S.tests i).card*(s^k*S.cut i) := by ring
      _ ≤ (s-1)^l*s^(S.tests i).card*((s-1)^k*s^(Cost.count S.moduli (S.cut i)+8)) :=
        Nat.mul_le_mul_left _ hk
      _ = (s-1)^(k+l)*s^(Cost.count S.moduli (S.cut i)+(S.tests i).card+8) := by
        simp only [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs'
        (Nat.add_le_add_right (S.count_full i) _))

theorem lower (hs : 3 ≤ s) (hx : s^8 ≤ X) :
    ∃ k : ℕ, X < s^(512*s*k^3) ∧ s^k*X ≤ (s-1)^k*s^(Cost.count S.moduli X+9) := by
  have hs' : 0 < s := by omega
  obtain ⟨i,hi,ht⟩ := S.locate (by rw [S.start]; exact hx : S.cut 0 ≤ X)
  obtain ⟨k,hki,hk⟩ := S.cut_gain hs i
  refine ⟨k,?_,?_⟩
  · apply (ht.trans_le (S.cut_upper hs (i+1))).trans_le
    apply Nat.pow_le_pow_right hs'
    rw [show 64*s*(2^(i+1))^3=512*s*(2^i)^3 by ring]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hki _)
  · have hp := (S.stage i).route.partial_bound hs' ht.le
    let m := queries (S.tests i) X
    calc
      _ ≤ s^k*(s^(m+1)*S.cut i) := Nat.mul_le_mul_left _ hp
      _ = s^(m+1)*(s^k*S.cut i) := by ring
      _ ≤ s^(m+1)*((s-1)^k*s^(Cost.count S.moduli (S.cut i)+8)) :=
        Nat.mul_le_mul_left _ hk
      _ = (s-1)^k*s^(Cost.count S.moduli (S.cut i)+m+9) := by
        simp only [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs'
        (Nat.add_le_add_right (S.count_add hi) _))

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
