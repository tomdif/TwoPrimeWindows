module
public import TwoPrimeWindows.FactorCycle

/-!
# Counting along the periodic tests

Each period ends with two positions that are expensive to omit.
Among the other positions, each can remove at most one unit of
exterior weight and add at most 1/h units to the selected total.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

namespace Cycle

variable (c : Cycle)

variable {n : ℕ} {P U : Finset ℕ}

def tall (i : ℕ) : ℝ := if i ≤ c.L then 0 else 1
def lateGain (i : ℕ) := if i ≤ c.L then 0 else c.gain i
def earlyLoss (i : ℕ) := if i ≤ c.L then c.loss i else 0

def high (P : Finset ℕ) := ∑ i ∈ P, c.tall (c.index i)
def low (P : Finset ℕ) := ∑ i ∈ P, (1-c.tall (c.index i))

def D := 1 + ratio c.l*(1/(c.h:ℝ)-c.η)

lemma blocks (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (n*c.N), f (c.index i) = n * ∑ i ∈ range c.N, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hh : c.index (n*c.N+i) = i := by
      rw [index,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (mem_range.mp hi)]
    rw [hh]

lemma geometric (n : ℕ) :
    ∑ i ∈ range n, (c.l:ℝ)^(i+1)*c.η =
      ratio c.l*((c.l:ℝ)^n*c.η-c.η) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,pow_succ]
    linarith only [congrArg (fun y : ℝ => y*(c.l:ℝ)^n*c.η) (ratio_step c.lo)]

lemma sum_tall : ∑ i ∈ range c.N, c.tall i = 2 := by
  have he : ∑ i ∈ range c.L, c.tall i = 0 := sum_eq_zero fun i hi =>
    ite_eq_left (mem_range.mp hi).le
  rw [N,sum_range_succ,sum_range_succ,sum_range_succ,he]
  norm_num [tall]

lemma sum_lateGain : ∑ i ∈ range c.N, c.lateGain i = 1+c.η := by
  have he : ∑ i ∈ range c.L, c.lateGain i = 0 := sum_eq_zero fun i hi =>
    ite_eq_left (mem_range.mp hi).le
  rw [N,sum_range_succ,sum_range_succ,sum_range_succ,he]
  simp [lateGain,gain]

lemma sum_earlyLoss : ∑ i ∈ range c.N, c.earlyLoss i = c.D := by
  have he : ∑ i ∈ range c.L, c.earlyLoss i = ratio c.l*(1/(c.h:ℝ)-c.η) := by
    rw [← c.top,← c.geometric]
    exact sum_congr rfl fun i hi => by
      rw [earlyLoss,ite_eq_left (mem_range.mp hi).le,loss,ite_eq_left (mem_range.mp hi)]
  rw [N,sum_range_succ,sum_range_succ,sum_range_succ,he]
  simp [earlyLoss,loss,D,add_comm]

lemma tall_nonneg (i : ℕ) : 0 ≤ c.tall i := by unfold tall; split <;> norm_num
lemma short_nonneg (i : ℕ) : 0 ≤ 1-c.tall i := by unfold tall; split <;> norm_num
lemma high_nonneg (P : Finset ℕ) : 0 ≤ c.high P := sum_nonneg fun _ _ => c.tall_nonneg _
lemma low_nonneg (P : Finset ℕ) : 0 ≤ c.low P := sum_nonneg fun _ _ => c.short_nonneg _

lemma split_count (P : Finset ℕ) : c.high P + c.low P = P.card := by
  rw [high,low,← sum_add_distrib]
  simp

lemma high_mono (h : U ⊆ P) : c.high U ≤ c.high P :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => c.tall_nonneg _)

lemma low_mono (h : U ⊆ P) : c.low U ≤ c.low P :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => c.short_nonneg _)

lemma high_range (n : ℕ) : c.high (range (n*c.N)) = (n:ℝ)*2 := by
  rw [high,c.blocks,c.sum_tall]

lemma low_range (n : ℕ) : c.low (range (n*c.N)) = (n:ℝ)*(c.L+1:ℝ) := by
  have hh := c.split_count (range (n*c.N))
  rw [c.high_range,card_range,N] at hh
  push_cast at hh
  unfold N
  linarith only [hh]

lemma early_nonneg (i : ℕ) : 0 ≤ c.earlyLoss i := by
  have := c.eta_pos
  unfold earlyLoss loss
  split_ifs <;> positivity

lemma late_nonneg (i : ℕ) : 0 ≤ c.lateGain i := by
  unfold lateGain
  split
  · exact le_rfl
  exact c.gain_nonneg _

lemma early_le (i : ℕ) : c.earlyLoss i ≤ 1 - c.tall i := by
  unfold earlyLoss tall
  split
  next hi =>
    rw [sub_zero,loss]
    rcases hi.eq_or_lt with rfl|h
    · simp
    rw [ite_eq_left h]
    exact (c.ramp (show i+1 ≤ c.L from h)).trans
      ((one_div_le_one_div_of_le (by norm_num) c.hlo).trans (by norm_num))
  rw [sub_self]

lemma loss_eq (i : ℕ) : c.loss i = c.earlyLoss i + c.b*c.tall i := by
  unfold earlyLoss tall loss
  split_ifs <;> simp <;> omega

lemma gain_bound (i : ℕ) : c.gain i ≤ c.lateGain i + (1/(c.h:ℝ))*(1-c.tall i) := by
  unfold lateGain tall
  split
  next hi =>
    rw [gain,ite_eq_left hi,sub_zero,mul_one,zero_add]
    exact c.ramp hi
  simp

lemma gain_sum (n : ℕ) (P : Finset ℕ) :
    c.take n P ≤ n*(1+c.η) + (1/(c.h:ℝ))*c.low (range (n*c.N) ∩ P) := by
  let R := range (n*c.N)
  have hh := sum_le_sum (s:=R ∩ P) fun i _ => c.gain_bound (c.index i)
  rw [sum_add_distrib,← mul_sum] at hh
  have he := sum_le_sum_of_subset_of_nonneg (show R ∩ P ⊆ range (n*c.N) from inter_subset_left)
    (f:=fun i => c.lateGain (c.index i)) (fun i _ _ => c.late_nonneg _)
  rw [c.blocks,c.sum_lateGain] at he
  exact hh.trans (add_le_add_left he _)

lemma take_le (n : ℕ) (P : Finset ℕ) :
    c.take n P ≤ n*(1+c.η) + (1/(c.h:ℝ))*c.low P :=
  (c.gain_sum n P).trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (c.low_mono inter_subset_right) (one_div_pos.mpr c.hpos).le) _)

lemma take_total (n : ℕ) (P : Finset ℕ) :
    c.take n P ≤ n*(1+c.η) + (1/(c.h:ℝ))*(n*(c.L+1:ℝ)) := by
  rw [← c.low_range]
  exact (c.gain_sum n P).trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (c.low_mono inter_subset_left) (one_div_pos.mpr c.hpos).le) _)

lemma leave_eq (n : ℕ) (P : Finset ℕ) :
    c.leave n P = (∑ i ∈ range (n*c.N) \ P, c.earlyLoss (c.index i)) +
      c.b*c.high (range (n*c.N) \ P) := by
  simp only [leave,c.loss_eq,sum_add_distrib,← mul_sum,high]

lemma split_sum (n : ℕ) (P : Finset ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range (n*c.N) \ P, f (c.index i)) +
    (∑ i ∈ range (n*c.N) ∩ P, f (c.index i)) = n * ∑ i ∈ range c.N, f i := by
  rw [← c.blocks]
  have he := sum_sdiff (f:=fun i => f (c.index i))
    (show range (n*c.N) ∩ P ⊆ range (n*c.N) from inter_subset_left)
  rwa [show range (n*c.N) \ (range (n*c.N) ∩ P) = range (n*c.N) \ P by ext; simp] at he

lemma high_forced (he : c.leave n P < c.K) : 2*(n:ℝ)-c.b/3 ≤ c.high P := by
  have hh := c.split_sum n P c.tall
  rw [c.sum_tall] at hh
  change c.high _ + c.high _ = _ at hh
  rw [c.leave_eq] at he
  have hs := c.high_mono (show range (n*c.N) ∩ P ⊆ P from inter_subset_right)
  have hn := sum_nonneg (s:=range (n*c.N) \ P) fun i _ => c.early_nonneg (c.index i)
  apply le_of_mul_le_mul_left _ c.bpos
  unfold K at he
  linarith only [mul_le_mul_of_nonneg_left hs c.bpos.le,congrArg ((c.b:ℝ) * ·) hh,he,
    hn,c.eta_pos]

lemma low_forced (he : c.leave n P < c.K) : (n:ℝ)*c.D-c.K ≤ c.low P := by
  have hh := c.split_sum n P c.earlyLoss
  rw [c.sum_earlyLoss] at hh
  have hs := sum_le_sum (s:=range (n*c.N) ∩ P) fun i _ => c.early_le (c.index i)
  have hu := hs.trans (c.low_mono inter_subset_right)
  rw [c.leave_eq] at he
  linarith only [hh,hu,he,mul_nonneg c.bpos.le (c.high_nonneg (range (n*c.N) \ P))]

end Cycle

end Factor.Scalar

end
end TwoPrimeWindows.Returns
