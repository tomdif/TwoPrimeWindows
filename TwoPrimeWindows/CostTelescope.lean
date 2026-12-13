module
public import TwoPrimeWindows.CostInterval

/-!
# A lower bound without the reciprocal sum

Over the interval following the i-th selected cut, use h=(i+2)^2.
The successive factors (h-1)/h telescope, losing only a bounded
factor even for schedules with a divergent reciprocal sum.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Cost

open Finset
open scoped Classical

variable {s X n K j : ℕ} {Q : Set ℕ} {P : ℕ → ℕ}

def CutSeries (Q : Set ℕ) (P : ℕ → ℕ) : Prop :=
  StrictMono P ∧ ∀ i, Cut Q (P i)

/-- The next logarithmic height is little-oh of P i / (i+2)^2. -/
def Moderate (s : ℕ) (P : ℕ → ℕ) : Prop :=
  ∀ c : ℕ, ∃ j, ∀ i ≥ j, P (i+1)^((i+2)^2*c) ≤ s^P i

lemma CutSeries.bases (hP : CutSeries Q P) (pos : ∀ q ∈ Q, 0 < q)
    (hr : Rigid s Q) :
    ∃ a : ℤ, ∃ N, ∀ i ≥ N, Base s Q a (P i) (P i) := by
  obtain ⟨a,M,ha⟩ := isolation pos hr
  obtain ⟨L,hL⟩ := determine_modulus pos hr ha.pos
  refine ⟨a,max L (s*a.natAbs),fun i hi => ?_⟩
  have hlarge := hi.trans (hP.1.id_le i)
  obtain ⟨hl,hs⟩ := max_le_iff.mp hlarge
  have hq := hP.2 i
  have hd : M ∣ P i := by
    exact_mod_cast hL (P i) (fun q h h' => by exact_mod_cast hq.2 q h (h'.trans hl))
  exact ⟨ha.enlarge (pos _ hq.1) hd,pos,hq.2,hs⟩

lemma saved_step (hi : P n ≤ P (n+1))
    (hb : ((n+2)^2-1)*s*P (n+1) ≤ (n+2)^2*(s-1)*P n*s^(late Q (P n) (P (n+1))).card)
    (h : (n+2)*s^n*P n ≤ K*(n+1)*(s-1)^n*s^count Q (P n)) :
    (n+1+2)*s^(n+1)*P (n+1) ≤ K*(n+1+1)*(s-1)^(n+1)*s^count Q (P (n+1)) := by
  let r := (late Q (P n) (P (n+1))).card
  have hc : r + count Q (P n) = count Q (P (n+1)) := count_split hi
  have he : (n+2)^2-1=(n+1)*(n+3) := by
    rw [show (n+2)^2=(n+1)*(n+3)+1 by ring]
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n+1 by omega)
  calc
    _ = s^n*(((n+2)^2-1)*s*P (n+1)) := by rw [he,pow_succ]; ring
    _ ≤ s^n*((n+2)^2*(s-1)*P n*s^r) := Nat.mul_le_mul_left _ hb
    _ = ((n+2)*s^n*P n)*((n+2)*(s-1)*s^r) := by ring
    _ ≤ (K*(n+1)*(s-1)^n*s^count Q (P n))*((n+2)*(s-1)*s^r) :=
      Nat.mul_le_mul_right _ h
    _ = _ := by rw [← hc,pow_add s r,pow_succ (s-1)]; ring

theorem CutSeries.bounded_loss (hP : CutSeries Q P) (hs : 3 ≤ s)
    (pos : ∀ q ∈ Q, 0 < q) (hr : Rigid s Q) (hg : Moderate s P) :
    ∃ K N : ℕ, ∀ i ≥ N, ∀ X, P i ≤ X → X ≤ P (i+1) →
      X*s^i ≤ K*(s-1)^i*s^count Q X := by
  obtain ⟨a,M,hM⟩ := hP.bases pos hr
  obtain ⟨L,hL⟩ := hg (s*a.natAbs)
  let N := M+L+2
  let K := (N+2)*s^N*P N
  have hs' : 0 < s := by omega
  have hp : 0 < s-1 := by omega
  have hh (i : ℕ) : 2 ≤ (i+2)^2 := by
    exact (by decide : 2 ≤ 2^2).trans (Nat.pow_le_pow_left (by omega) _)
  have hc (i : ℕ) (hi : N ≤ i) :
      (i+2)*s^i*P i ≤ K*(i+1)*(s-1)^i*s^count Q (P i) := by
    induction i,hi using Nat.le_induction with
    | base =>
      exact le_trans (le_trans (Nat.le_mul_of_pos_right K (Nat.succ_pos N))
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp))) (Nat.le_mul_of_pos_right _ (Nat.pow_pos hs'))
    | succ n hn ih =>
      have he := hP.1 (Nat.lt_succ_self n)
      have hd := (hP.2 (n+1)).2 _ (hP.2 n).1 he.le
      have hle := hP.1.id_le n
      exact saved_step he.le ((hM n (by unfold N at hn; omega)).to_next hs
        ((show 2 ≤ n by unfold N at hn; omega).trans hle) (hP.2 (n+1)) hd he (hh n)
        (hL n (by unfold N at hn; omega))) ih
  refine ⟨4*s*K,N,fun i hi X hl hu => ?_⟩
  have hinside := (hM i (by unfold N at hi; omega)).to_inside hs (hh i)
    ((Nat.pow_le_pow_left hu _).trans (hL i (by unfold N at hi; omega)))
  have hsaved : s^i*P i ≤ K*(s-1)^i*s^count Q (P i) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < i+1 by omega)
    calc
      _ ≤ (i+2)*s^i*P i := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ ≤ _ := (hc i hi).trans (le_of_eq (by ring))
  calc
    _ ≤ 4*s*P i*s^(late Q (P i) X).card*s^i := Nat.mul_le_mul_right _ hinside
    _ = (4*s*s^(late Q (P i) X).card)*(s^i*P i) := by ring
    _ ≤ (4*s*s^(late Q (P i) X).card)*(K*(s-1)^i*s^count Q (P i)) :=
      Nat.mul_le_mul_left _ hsaved
    _ = _ := by rw [← count_split hl,pow_add]; ring

end LocalTransfer.Dyadic.Profile.Cost
