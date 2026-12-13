module
public import TwoPrimeWindows.PairedCycle
public import TwoPrimeWindows.SeriesCost

/-!
# One schedule on all positive scales

The cycle lengths grow doubly exponentially. The opening tests
in each cycle ensure that eventual avoidance suffices.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Paired

open _root_.LocalTransfer.Dyadic.Profile.Tree

variable {s c i k X : ℕ}

structure Plan (s c : ℕ) (S : Series s) : Prop where
  start : S.cut 0 = s^c
  cycle : ∀ i, Cycle s c i (S.cut i) (S.cut (i+1)) (S.tests i)

private def State (s c i : ℕ) :=
  {p : ℕ // 0 < p ∧ s^c*i.factorial ∣ p}

/-- The set of moduli is fixed independently of the profile. -/
theorem schedule (hs : 3 ≤ s) (hc : c=depth s) : ∃ S : Series s, Plan s c S := by
  have hs' : 0 < s := by omega
  have step (i : ℕ) (p : State s c i) :
      ∃ t : State s c (i+1), ∃ A, Cycle s c i p.val t.val A := by
    obtain ⟨t,A,h⟩ := build_cycle hs hc p.property.1 p.property.2
    exact ⟨⟨t,h.pos,h.next⟩,A,h⟩
  choose successor batch h using step
  let root : State s c 0 := ⟨s^c,by positivity,by simp⟩
  let p : ∀ i : ℕ, State s c i := Nat.rec root successor
  let S : Series s := ⟨fun i => (p i).val,fun i => batch i (p i),
    fun i => (h i (p i)).toSegment,fun i => (h i (p i)).enter⟩
  exact ⟨S,rfl,fun i => h i (p i)⟩

namespace Plan
variable {S : Series s} (p : Plan s c S)
include p

lemma scale (hs : 0 < s) (hi : S.cut i ≤ X) (hk : 0 < k) (hx : X < s^(2^k)) :
    2^(i+1) ≤ 4*k := by
  cases i with
  | zero => norm_num; omega
  | succ j =>
    have h := ((p.cycle j).growth.trans hi).trans_lt hx
    have he : 2^j < k := by
      by_contra! hn
      exact h.not_ge (Nat.pow_le_pow_right hs (Nat.pow_le_pow_right (by decide) hn))
    rw [pow_succ,pow_succ]
    omega

theorem price (hs : 3 ≤ s) (hx : 0 < X) (hk : 0 < k) (hX : X < s^(2^k)) :
    s^(Cost.count S.moduli X) ≤ s^((4*fee s c+1)*k)*X := by
  have hs' : 0 < s := by omega
  rcases lt_or_ge X (S.cut 0) with h|h
  · rw [S.count_before h,pow_zero]
    exact Nat.mul_pos (Nat.pow_pos hs') hx
  obtain ⟨i,hi,ht⟩ := S.locate h
  refine S.price_at hs' (c:=fee s c) (fun j => (p.cycle j).price) h ht ?_
  linarith only [Nat.mul_le_mul_left (fee s c) (p.scale hs' hi hk hX),hk]

lemma cut_upper (hs : 0 < s) (i : ℕ) : S.cut i ≤ s^(fee s c*2^(2^i)) := by
  induction i with
  | zero =>
    rw [p.start]
    apply Nat.pow_le_pow_right hs
    unfold fee
    norm_num
    omega
  | succ i ih =>
    apply ((p.cycle i).route.upper hs).trans
    apply (Nat.mul_le_mul_left _ ih).trans
    rw [← pow_add]
    apply Nat.pow_le_pow_right hs
    rw [← mul_add,← mul_two,← pow_succ]
    have hp : 0 < 2^i := by positivity
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by rw [pow_succ]; omega))

theorem lower (hs : 3 ≤ s) (hx : s^c ≤ X) :
    ∃ k : ℕ, X < s^(fee s c*2^(2*k)) ∧
      s^k*X ≤ (s-1)^k*s^(Cost.count S.moduli X+(c+1)) := by
  have hs' : 0 < s := by omega
  obtain ⟨i,hi,ht⟩ := S.locate (by rw [p.start]; exact hx : S.cut 0 ≤ X)
  have hr (j : ℕ) : ∃ l ≥ 2^j, ∃ n, Route s (S.cut j) (S.cut (j+1)) n l (S.tests j) :=
    ⟨2^j*4,by omega,_,(p.cycle j).route⟩
  obtain ⟨k,hki,hk⟩ := S.lower_at hs p.start hr hi ht
  refine ⟨k,(ht.trans_le (p.cut_upper hs' (i+1))).trans_le ?_,hk⟩
  exact Nat.pow_le_pow_right hs' (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (by rw [pow_succ]; omega)))

end Plan

/-- The surplus required by this one recognizing set is of order
log log X. All inequalities are integer inequalities at every cutoff. -/
theorem log_log_schedule (hs : 3 ≤ s) :
    ∃ Q : Set ℕ, (∀ q ∈ Q, 0 < q) ∧ Cofinal Q ∧
      (∀ x : Profile, EventuallyOutside s Q x ↔ ∃ a, x.ordinary a) ∧
      (∀ X : ℕ, 0 < X → ∀ k : ℕ, 0 < k → X < s^(2^k) →
        s^(Cost.count Q X) ≤ s^((4*fee s (depth s)+1)*k)*X) ∧
      ∀ X : ℕ, s^(depth s) ≤ X → ∃ k : ℕ,
        X < s^(fee s (depth s)*2^(2*k)) ∧
        s^k*X ≤ (s-1)^k*s^(Cost.count Q X+(depth s+1)) := by
  obtain ⟨S,p⟩ := schedule hs (c:=depth s) rfl
  exact ⟨S.moduli,S.positive,S.cofinal,S.recognition hs,fun _ hx _ hk hX =>
    p.price hs hx hk hX,fun _ hx => p.lower hs hx⟩

end LocalTransfer.Dyadic.Profile.Paired
