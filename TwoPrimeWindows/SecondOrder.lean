module
public import TwoPrimeWindows.CostEstimate

/-!
# The cost above the leading term must diverge

We use the integer comparison K X < s ^ N(X), so the theorem is
independent of a choice of logarithm. The reciprocal hypothesis is
stated as the Cauchy criterion with integer rescalings.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Cost

open Finset
open scoped Classical

/-- Uniformly small finite reciprocal tails, at every integer scale. -/
def SummableTails (Q : Set ℕ) : Prop :=
  ∀ c : ℕ, ∃ Y ≥ c, ∀ X, loss c (late Q Y X) ≤ 1/2

variable {Q : Set ℕ} {s X Y L M K : ℕ}

lemma pow_gain (hs : 2 ≤ s) (k : ℕ) : k*(s-1)^k ≤ (s-1)*s^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = k*(s-1)^k*(s-1)+(s-1)^k*(s-1) := by rw [pow_succ]; ring
      _ ≤ (s-1)*s^k*(s-1)+s^k*(s-1) := Nat.add_le_add (Nat.mul_le_mul_right _ ih)
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le s 1) k))
      _ = (s-1)*s^k*((s-1)+1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega),pow_succ,Nat.mul_assoc]

/-- If the only profiles passing all tests are integers, then
N(X) - log_s X tends to positive infinity under reciprocal summability. -/
theorem second_order (hs : 3 ≤ s) (pos : ∀ q ∈ Q, 0 < q)
    (hr : Rigid s Q) (ht : SummableTails Q) (K : ℕ) :
    ∃ L, ∀ X ≥ L, K*X < s^count Q X := by
  obtain ⟨a,m,ha⟩ := isolation pos hr
  obtain ⟨Y,hy,hY⟩ := ht (s*a.natAbs)
  have hb := ha.base pos hy
  let M := m*Y.factorial
  let k := (s-1)*(4*s*M*K)
  have hs' : 2 ≤ s := by omega
  obtain ⟨L,P,hP,h⟩ := hb.savings hs' hr k
  refine ⟨max L (2*Y),fun X hx => ?_⟩
  have he := h.estimate hs' hb (le_trans (le_max_left ..) hx)
    (le_trans (le_max_right ..) hx) (hY X)
  rw [hP] at he
  have hg : 4*s*M*K*(s-1)^k ≤ s^k := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < s-1 by omega)
    rw [← Nat.mul_assoc]
    exact pow_gain hs' k
  by_contra! hn
  apply he.not_ge
  calc
    _ ≤ 4*s*M*(s-1)^k * (K*X) := Nat.mul_le_mul_left _ hn
    _ = X*(4*s*M*K*(s-1)^k) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hg

lemma through_step (Q : Set ℕ) (n : ℕ) :
    through Q (n+1) = if n+1 ∈ Q then insert (n+1) (through Q n) else through Q n := by
  ext q
  split <;> simp only [mem_through,mem_insert] <;> grind

lemma count_unbounded (hu : ∀ L : ℕ, ∃ q ∈ Q, L < q) (b n : ℕ) :
    ∃ Y ≥ b, n ≤ count Q Y := by
  induction n with
  | zero => exact ⟨b,le_rfl,Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨X,hx,hn⟩ := ih
    obtain ⟨q,hq,hy⟩ := hu X
    refine ⟨q,by omega,?_⟩
    have hne : q ∉ through Q X := by simp [hy.not_ge]
    have hs : insert q (through Q X) ⊆ through Q q := by
      intro x h
      simp only [mem_insert,mem_through] at *
      grind
    have hc := card_le_card hs
    rw [card_insert_of_notMem hne] at hc
    exact (Nat.succ_le_succ hn).trans hc

private lemma loss_step {n c : ℕ} (hy : Y ≤ n) :
    loss c (late Q Y (n+1)) =
      if n+1 ∈ Q then (c:ℚ)/(n+1 : ℕ) + loss c (late Q Y n) else loss c (late Q Y n) := by
  split
  · next h =>
    have he : late Q Y (n+1) = insert (n+1) (late Q Y n) := by
      ext q
      simp only [mem_insert,mem_late]
      grind
    rw [he]
    exact sum_insert (by simp)
  · next h =>
    have he : late Q Y (n+1) = late Q Y n := by
      ext q
      simp only [mem_late]
      grind
    rw [he]

/-- A finite geometric majorant for the reciprocal tail. -/
theorem tail_bound (hs : 2 ≤ s)
    (hk : ∀ q ≥ Y, s^count Q q ≤ K*q) (c : ℕ) (hx : Y ≤ X) :
    loss c (late Q Y X) + (c:ℚ)*K/(s:ℚ)^count Q X ≤ (c:ℚ)*K/(s:ℚ)^count Q Y := by
  induction X,hx using Nat.le_induction with
  | base => simp [late,loss]
  | succ n hn ih =>
    rw [loss_step hn]
    have ht := through_step Q n
    by_cases he : n+1 ∈ Q
    · simp only [he, ↓reduceIte] at ht ⊢
      have hc : count Q (n+1) = count Q n + 1 := by
        unfold count
        rw [ht,card_insert_of_notMem (by simp)]
      have hu := hk (n+1) (by omega)
      rw [hc] at hu ⊢
      have hp : (0:ℚ) < s := by exact_mod_cast (by omega : 0 < s)
      have hu' : (s:ℚ)^(count Q n+1) ≤ (K:ℚ)*(n+1:ℕ) := by exact_mod_cast hu
      have h₁ : (c:ℚ)/(n+1:ℕ) ≤ (c:ℚ)*K/(s:ℚ)^(count Q n+1) := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hu' (by positivity)
      have h₂ : (c:ℚ)*K/(s:ℚ)^(count Q n+1)*2 ≤ (c:ℚ)*K/(s:ℚ)^count Q n := by
        rw [pow_succ]
        have hq : (2:ℚ) ≤ s := by exact_mod_cast hs
        field_simp
        exact mul_le_mul_of_nonneg_left hq (by positivity)
      linarith
    · simp only [he, ↓reduceIte] at ht ⊢
      unfold count
      rw [ht]
      exact ih

theorem summable_of_bound (hs : 2 ≤ s) (hu : ∀ L : ℕ, ∃ q ∈ Q, L < q)
    (hk : ∀ X ≥ L, s^count Q X ≤ K*X) : SummableTails Q := by
  intro c
  obtain ⟨Y,hy,hY⟩ := count_unbounded hu (max L c) (c*K*2)
  refine ⟨Y,by omega,fun X => ?_⟩
  rcases le_total Y X with hx|hx
  · have h := tail_bound hs (Y:=Y) (fun q hq => hk q (by omega)) c hx
    have h₂ : c*K*2 ≤ s^count Q Y := hY.trans
      ((count Q Y).lt_two_pow_self.le.trans (Nat.pow_le_pow_left hs _))
    have hp : (0:ℚ) < s := by exact_mod_cast (by omega : 0 < s)
    have h₃ : (c:ℚ)*K/(s:ℚ)^count Q Y ≤ 1/2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
      exact_mod_cast h₂
    exact (le_add_of_nonneg_right (by positivity)).trans (h.trans h₃)
  · have he : late Q Y X = ∅ := by
      ext q
      simp only [mem_late,notMem_empty,iff_false]
      omega
    rw [he]
    simp [loss]

/-- No schedule with bounded additive overhead can recognize the integers.
Here K is an arbitrary multiplicative allowance after exponentiation. -/
theorem no_bounded_cost (hs : 3 ≤ s) (pos : ∀ q ∈ Q, 0 < q)
    (hr : Rigid s Q) (K L : ℕ) : ∃ X ≥ L, K*X < s^count Q X := by
  by_contra! hn
  obtain ⟨a,m,ha⟩ := isolation pos hr
  have ht := summable_of_bound (by omega : 2 ≤ s) (ha.unbounded pos) hn
  obtain ⟨N,hN⟩ := second_order hs pos hr ht K
  exact (hN (max L N) (le_max_right _ _)).not_ge (hn _ (le_max_left _ _))

end LocalTransfer.Dyadic.Profile.Cost
