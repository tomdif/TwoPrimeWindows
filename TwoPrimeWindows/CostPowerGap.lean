module
public import TwoPrimeWindows.CostTelescope
public import Mathlib.Data.Nat.Log

/-!
# Power bounds on the distance to the next cut

If there is a cut in (X,X^L] for every sufficiently large X,
then every recognizing schedule pays at least order log log X.
A selected sequence may skip any number of intermediate cuts.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Cost

open Finset
open scoped Classical

variable {Q : Set ℕ} {P : ℕ → ℕ} {s j i m L A X n : ℕ}

/-- At least one cut in every sufficiently late power interval. -/
def PowerCuts (Q : Set ℕ) (L : ℕ) : Prop :=
  ∃ Z, ∀ X ≥ Z, ∃ p, Cut Q p ∧ X < p ∧ p ≤ X^L

lemma CutSeries.grows (hp : CutSeries Q P) (pos : ∀ q ∈ Q, 0 < q) (i : ℕ) :
    2^i ≤ P i := by
  induction i with
  | zero => rw [pow_zero]; exact pos _ (hp.2 0).1
  | succ i ih =>
    have hl := hp.1 (Nat.lt_succ_self i)
    obtain ⟨a,ha⟩ := (hp.2 (i+1)).2 _ (hp.2 i).1 hl.le
    have ht : 2 ≤ a := by
      by_contra! hn
      have hx : P (i+1) ≤ P i := by
        rw [ha]
        simpa using Nat.mul_le_mul_left (P i) (show a ≤ 1 by omega)
      exact hl.not_ge hx
    rw [pow_succ,ha]
    exact Nat.mul_le_mul ih ht

private lemma log_cube (hi : i ≤ n) (hm : 2048*m ≤ n) :
    (n+1)*(i+2)^2*m ≤ 2^n := by
  let t := n/4
  have ht : n+2 ≤ 8*(t+1) := by unfold t; omega
  have hh : 512*m ≤ t+1 := by unfold t; omega
  have hpow : (t+1)^4 ≤ 2^n := by
    apply (Nat.pow_le_pow_left (show t+1 ≤ 2^t from t.lt_two_pow_self) 4).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold t; omega)
  calc
    _ ≤ (8*(t+1))*(8*(t+1))^2*m :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _))
    _ = (t+1)^3*(512*m) := by ring
    _ ≤ (t+1)^3*(t+1) := Nat.mul_le_mul_left _ hh
    _ = (t+1)^4 := by ring
    _ ≤ 2^n := hpow

lemma CutSeries.moderate (hp : CutSeries Q P) (pos : ∀ q ∈ Q, 0 < q)
    (hs : 2 ≤ s) (h : ∀ i, P (i+1) ≤ P i^L) : Moderate s P := by
  intro c
  refine ⟨2048*(L*c),fun i hi => ?_⟩
  let n := Nat.log 2 (P i)
  have hn : i ≤ n := Nat.le_log_of_pow_le (by decide) (hp.grows pos i)
  have ha := pos (P i) (hp.2 i).1
  have hg := log_cube hn (hi.trans hn)
  have hb : P i ≤ 2^(n+1) := (Nat.lt_pow_succ_log_self (by decide) _).le
  calc
    _ ≤ ((2^(n+1))^L)^((i+2)^2*c) := Nat.pow_le_pow_left
      ((h i).trans (Nat.pow_le_pow_left hb _)) _
    _ = 2^((n+1)*(i+2)^2*(L*c)) := by rw [← pow_mul,← pow_mul]; congr 1; ring
    _ ≤ 2^P i := Nat.pow_le_pow_right (by decide) (hg.trans (Nat.pow_log_le_self _ ha.ne'))
    _ ≤ _ := Nat.pow_le_pow_left hs _

lemma PowerCuts.series (h : PowerCuts Q L) :
    ∃ P, CutSeries Q P ∧ ∀ i, P (i+1) ≤ P i^L := by
  obtain ⟨Z,hZ⟩ := h
  let State := {x : ℕ // Z ≤ x ∧ Cut Q x}
  obtain ⟨p,hp,hl,_⟩ := hZ Z le_rfl
  have step (x : State) : ∃ y : State, x.val < y.val ∧ y.val ≤ x.val^L := by
    obtain ⟨q,hq,hh,hb⟩ := hZ x.val x.property.1
    exact ⟨⟨q,x.property.1.trans hh.le,hq⟩,hh,hb⟩
  choose next hn using step
  let seq : ℕ → State := Nat.rec ⟨p,hl.le,hp⟩ (fun _ x => next x)
  exact ⟨fun i => (seq i).val,⟨strictMono_nat_of_lt_succ fun i => (hn (seq i)).1,
    fun i => (seq i).property.2⟩,fun i => (hn (seq i)).2⟩

lemma CutSeries.interval (hp : CutSeries Q P) (hx : P j ≤ X) :
    ∃ i ≥ j, P i ≤ X ∧ X < P (i+1) := by
  have he : ∃ i, X < P (i+1) := ⟨X,hp.1.id_le (X+1)⟩
  have hu := Nat.find_spec he
  refine ⟨Nat.find he,by
    by_contra! hn
    exact hu.not_ge ((hp.1.monotone hn).trans hx),?_,hu⟩
  cases eq : Nat.find he with
  | zero => exact (hp.1.monotone (Nat.zero_le _)).trans hx
  | succ i => exact le_of_not_gt (Nat.find_min he (show i < Nat.find he by omega))

/-- A log-log lower bound, with no summability assumption. -/
theorem PowerCuts.lower (h : PowerCuts Q L) (hs : 3 ≤ s)
    (pos : ∀ q ∈ Q, 0 < q) (hr : Rigid s Q) :
    ∃ K B N : ℕ, ∀ X ≥ N, ∃ i : ℕ, X < B^(L^(i+1)) ∧
      X*s^i ≤ K*(s-1)^i*s^count Q X := by
  obtain ⟨P,hp,hd⟩ := h.series
  obtain ⟨K,N,hK⟩ := hp.bounded_loss hs pos hr (hp.moderate pos (by omega) hd)
  have he (i : ℕ) : P i ≤ P 0^(L^i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,pow_mul]
      exact (hd i).trans (Nat.pow_le_pow_left ih _)
  refine ⟨K,P 0,P N,fun X hx => ?_⟩
  obtain ⟨i,hi,hl,hu⟩ := hp.interval hx
  exact ⟨i,hu.trans_le (he _),hK i hi X hl hu.le⟩

end LocalTransfer.Dyadic.Profile.Cost
