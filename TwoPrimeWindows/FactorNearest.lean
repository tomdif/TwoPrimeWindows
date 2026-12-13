module
public import TwoPrimeWindows.FactorLength

/-!
# Nearest and upward rounding on two prefixes

At the later prefix the prescribed exterior lets us use signed
corrections to the nearest number of large steps. At an earlier
prefix rounding upward is enough. The resulting counts improve the
uniform lower bound for the same periodic examples.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

namespace Cycle

variable (c : Cycle)

variable {n : ℕ} {P W : Finset ℕ}

lemma rest_ge (hw : W ⊆ c.large n P) : c.smallLoss n P ≤ c.rest n P W := by
  have hh := sum_sdiff (f:=fun i => c.earlyLoss (c.index i)) (hw.trans (c.large_sub n P))
  have he : ∑ i ∈ W, c.earlyLoss (c.index i) = 0 := by
    apply sum_eq_zero
    intro i hi
    exact ite_eq_right (not_le.mpr (mem_filter.mp (hw hi)).2)
  rw [he,add_zero] at hh
  rw [smallLoss,← hh]
  exact sum_le_sum (fun _ _ => le_add_of_nonneg_right (c.late_nonneg _))

lemma nearest (hc : Endpoints c.x (n*c.N) P) (hs : c.take n P ≤ c.K-1)
    (he : c.K ≤ c.leave n P) : c.smallLoss n P < c.b/3 := by
  by_contra! hu
  rcases le_or_gt (jumps c.b) (c.large n P).card with ht|ht
  · obtain ⟨W,hw,hc'⟩ := exists_subset_card_eq ht
    have hh := hu.trans (c.rest_ge hw)
    exact c.exclude hc hs hw (by rw [hc']; exact c.jumps_low.trans hh)
      (by rw [hc']; exact c.jumps_high.trans hh)
  have hh : (((c.large n P).card:ℝ)+1)*c.b ≤ (jumps c.b:ℝ)*c.b :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast ht) c.bpos.le
  apply c.exclude (W:=c.large n P) hc hs subset_rfl
  · linarith only [c.rest_add n P,he]
  exact le_trans (by linarith only [hh,c.jumps_high,c.bpos]) (c.rest_nonneg ..)

def up (b : ℕ) := (b+2)/3

def slack := 2*(c.b:ℝ)/3 + c.η/3

lemma slack_nonneg : 0 ≤ c.slack := by unfold slack; linarith only [c.bpos,c.eta_pos]

lemma slack_budget : 0 ≤ c.K-c.slack := by
  unfold slack
  linarith only [c.budget_pos,c.blo,c.eta_le]

lemma up_low : c.K ≤ (up c.b:ℝ)*c.b := by
  have hh : (c.b:ℝ) ≤ 3 * up c.b := by
    exact_mod_cast (show c.b ≤ 3 * up c.b by unfold up; omega)
  unfold K
  linarith only [c.eta_pos,mul_le_mul_of_nonneg_right hh c.bpos.le]

lemma up_high : (up c.b:ℝ)*c.b ≤ c.K+c.slack := by
  have hh : 3 * (up c.b:ℝ) ≤ c.b + 2 := by
    exact_mod_cast (show 3 * up c.b ≤ c.b + 2 by unfold up; omega)
  unfold slack K
  linarith only [mul_le_mul_of_nonneg_right hh c.bpos.le]

lemma upward (hc : Endpoints c.x (n*c.N) P) (hs : c.take n P ≤ c.K-c.slack) :
    2*(n:ℝ) - ((c.b:ℝ)-1)/3 ≤ c.high P := by
  have h : (c.large n P).card < up c.b := by
    by_contra! ht
    obtain ⟨W,hw,he⟩ := exists_subset_card_eq ht
    have hh := c.gain_ok.forbid c.loss_ok c.zpos c.target (fun _ => c.gain_nonneg _)
      hc hs W (hw.trans (c.large_sub n P))
    rw [c.large_sum hw,he] at hh
    exact c.up_high.not_gt (hh c.up_low)
  have hh : 3*((c.large n P).card:ℝ)+1 ≤ c.b := by
    unfold up at h
    exact_mod_cast (show 3*(c.large n P).card+1 ≤ c.b by omega)
  have hv : c.high (range (n*c.N) \ P) = ((c.large n P).card:ℝ) := by
    rw [high,large]
    simp only [tall,← not_lt,ite_not,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hm := c.missing_le n P
  linarith only [c.tall_before n P,hm,hv,hh]

/-- The residual weights from earlier periods cost at most 1/6 in the
crossing estimate. -/
lemma small_error (hl : c.b^2 ≤ c.l^c.L) (hh : 3 ≤ c.h) :
    2*c.η*c.targetSize ≤ (c.D + 2*c.η)/6 ∧ 2*c.η/3 ≤ 1/30 := by
  have hp : (3:ℝ) ≤ c.h := by exact_mod_cast hh
  have hb : 25 ≤ (c.b:ℝ)^2 := by nlinarith only [c.blo]
  have he : (c.b:ℝ)^2*c.η ≤ 1/(c.h:ℝ) := by
    rw [← c.top]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) c.eta_pos.le
  have hr := mul_le_mul_of_nonneg_right (ratio_one c.lo)
    (sub_nonneg.mpr (show c.η ≤ 1/(c.h:ℝ) by simpa using c.ramp (Nat.zero_le _)))
  have ht : 1/(c.h:ℝ) ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) hp
  constructor
  · unfold targetSize D
    linarith only [hr,ht,he,c.eta_pos]
  linarith only [ht,he,mul_le_mul_of_nonneg_right hb c.eta_pos.le]

lemma past {a : ℝ} (hl : c.b^2 ≤ c.l^c.L) (hh : 3 ≤ c.h)
    (ha : 0 ≤ a) (ht : n = c.b^2 ∨ c.K-a < c.take (n+1) P) :
    c.targetSize - a - c.η/3 - 1/6 - c.D ≤ n*c.D := by
  rcases ht with rfl|ht
  · push_cast
    unfold targetSize
    linarith only [ha,c.eta_pos,c.D_lo,le_mul_of_one_le_right (sq_nonneg (c.b:ℝ)) c.D_lo,
      sq_nonneg (c.b:ℝ)]
  have he := ht.trans_le (c.take_max _ _)
  rw [show c.K = c.targetSize - c.η/3 by unfold K targetSize; ring,Nat.cast_succ] at he
  have hp : 0 < c.D + 2*c.η := by linarith only [c.eta_pos,c.D_lo]
  apply le_of_mul_le_mul_right _ hp
  linarith only [mul_le_mul_of_nonneg_right he.le (zero_le_one.trans c.D_lo),
    (c.small_error hl hh).1,mul_nonneg ha c.eta_pos.le,sq_nonneg c.η]

end Cycle

end Factor.Scalar

end
end TwoPrimeWindows.Returns
