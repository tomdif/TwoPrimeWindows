module
public import TwoPrimeWindows.FactorReserve
public import TwoPrimeWindows.FactorSpecified

/-!
# A fixed test using only the extreme multipliers

The test runs slightly fewer than (b²−b)/3 periods. Its selected
weight is too small for any proposed set below the bound. If there
are enough unselected large steps, use the nearest integer to b/3
of them. Otherwise use them all.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

namespace Cycle

variable (c : Cycle)

def rounds (b : ℕ) := (b^2 - b - 3)/3

def jumps (b : ℕ) := (b+1)/3

lemma round_low : baseline c.b - 5/3 ≤ (rounds c.b:ℝ) := by
  have hh : c.b^2 ≤ 3 * rounds c.b + c.b + 5 := by unfold rounds; omega
  have he : (c.b:ℝ)^2 ≤ 3 * rounds c.b + c.b + 5 := by exact_mod_cast hh
  unfold baseline
  linarith only [he]

lemma round_high : (rounds c.b:ℝ) ≤ baseline c.b - 1 := by
  have hn : c.b + 3 ≤ c.b^2 := by nlinarith only [c.big]
  have hh : 3 * rounds c.b + c.b + 3 ≤ c.b^2 := by unfold rounds; omega
  have he : 3 * (rounds c.b:ℝ) + c.b + 3 ≤ (c.b:ℝ)^2 := by exact_mod_cast hh
  unfold baseline
  linarith only [he]

lemma rounds_le : 3 * rounds c.b ≤ c.b^2 := by unfold rounds; omega

lemma jumps_le : jumps c.b ≤ rounds c.b := by
  have he : 2*c.b + 4 ≤ c.b^2 := by nlinarith only [c.big]
  unfold jumps rounds
  omega

lemma jumps_low : c.K - (jumps c.b:ℝ)*c.b ≤ c.b/3 := by
  have hh : (c.b:ℝ) ≤ 3 * jumps c.b + 1 := by
    exact_mod_cast (show c.b ≤ 3 * jumps c.b + 1 by unfold jumps; omega)
  have hk := c.K_le
  unfold targetSize at hk
  linarith only [hk,mul_le_mul_of_nonneg_right hh c.bpos.le]

lemma jumps_high : (jumps c.b:ℝ)*c.b - (c.K+1) ≤ c.b/3 := by
  have hh : 3 * (jumps c.b:ℝ) ≤ c.b + 1 := by
    exact_mod_cast (show 3 * jumps c.b ≤ c.b + 1 by unfold jumps; omega)
  have hk := c.K_ge
  unfold targetSize at hk
  linarith only [hk,mul_le_mul_of_nonneg_right hh c.bpos.le]

variable {P : Finset ℕ}

lemma gain_short (hh : c.h = c.b) (hp : (P.card:ℝ) ≤ fixedCenter c.l c.b - 7) :
    c.take (rounds c.b) P ≤ c.K-1 := by
  have hg := c.take_cap (rounds c.b) P
  rw [hh] at hg
  have he := c.ramp (Nat.zero_le _)
  rw [hh,pow_zero,one_mul,le_div_iff₀ c.bpos] at he
  have ht := mul_le_mul_of_nonneg_left c.round_high
    (show 0 ≤ (c.b:ℝ)-1 by linarith only [c.blo])
  unfold fixedCenter at hp
  unfold baseline at ht hp
  unfold K
  apply le_of_mul_le_mul_left _ c.bpos
  linarith only [hg,hp,ht,he,mul_le_mul_of_nonneg_right (ratio_two c.lo) c.bpos.le]

lemma budget (hh : c.h = c.b) (hl : c.b^2 ≤ c.l^c.L) :
    baseline c.b + ratio c.l*c.b/3 - 10/3 ≤ (rounds c.b:ℝ)*c.D := by
  have he := c.eta_budget hl c.rounds_le
  push_cast at he
  have hr := zero_le_one.trans (ratio_one c.lo)
  have := c.eta_pos
  have hs := mul_le_mul (ratio_two c.lo) he
    (by positivity : 0 ≤ 3*(rounds c.b:ℝ)*c.η) (by norm_num)
  have ht := mul_le_mul_of_nonneg_left c.round_low hr
  have hu : (ratio c.l)*(c.b:ℝ)/3 - 4/3 ≤
      ratio c.l*(1/(c.b:ℝ))*(rounds c.b:ℝ) := by
    have hp := c.bpos
    have hz : ratio c.l * ((c.b:ℝ)+5) ≤ 4*c.b := by
      linarith only [mul_le_mul_of_nonneg_right (ratio_two c.lo)
        (by positivity : (0:ℝ) ≤ c.b+5),c.blo]
    unfold baseline at ht
    field_simp
    linarith only [ht,hz]
  unfold D
  rw [hh]
  linarith only [hu,hs,c.round_low]

lemma need_large (hh : c.h = c.b) (hl : c.b^2 ≤ c.l^c.L)
    (hp : (P.card:ℝ) ≤ fixedCenter c.l c.b - 7) :
    c.K ≤ c.leave (rounds c.b) P := by
  have ht : 0 ≤ ((c.b:ℝ)-1)*c.missing (rounds c.b) P :=
    mul_nonneg (by linarith only [c.blo]) (le_max_right _ _)
  have he := c.K_le
  unfold targetSize at he
  have hr : baseline c.b = ((c.b:ℝ)^2-c.b)/3 := rfl
  unfold fixedCenter at hp
  linarith only [c.budget hh hl,c.gap_total (rounds c.b) P,ht,
    c.tall_before (rounds c.b) P,c.split_count P,c.round_low,hr,hp,he]

lemma need_small (hh : c.h = c.b) (hl : c.b^2 ≤ c.l^c.L)
    (hp : (P.card:ℝ) ≤ fixedCenter c.l c.b - 7) :
    c.b/3 ≤ rounds c.b*(c.D+1) - (P.card:ℝ) := by
  unfold fixedCenter at hp
  linarith only [c.budget hh hl,c.round_low,hp]

theorem specified_lower (hh : c.h = c.b) (hl : c.b^2 ≤ c.l^c.L)
    (hc : Endpoints c.x (rounds c.b*c.N) P) :
    fixedCenter c.l c.b - 7 < (P.card:ℝ) := by
  by_contra! hp
  have hg := c.gain_short hh hp
  let n := rounds c.b
  rcases le_or_gt (jumps c.b) (c.large n P).card with ht|ht
  · obtain ⟨W,hw,hw',he⟩ := c.reserve_mass c.jumps_le ht
    have hu := (c.need_small hh hl hp).trans he
    exact c.exclude hc hg hw (by rw [hw']; exact c.jumps_low.trans hu)
      (by rw [hw']; exact c.jumps_high.trans hu)
  have he : (((c.large n P).card:ℝ)+1)*c.b ≤ (jumps c.b:ℝ)*c.b :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast ht) c.bpos.le
  apply c.exclude (W:=c.large n P) hc hg subset_rfl
  · have hz : c.K ≤ c.leave n P := c.need_large hh hl hp
    linarith only [c.rest_add n P,hz]
  exact le_trans (by linarith only [he,c.jumps_high,c.bpos]) (c.rest_nonneg ..)

end Cycle

end Factor.Scalar

end
end TwoPrimeWindows.Returns
