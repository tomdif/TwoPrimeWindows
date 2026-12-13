module
public import TwoPrimeWindows.FactorSpacing

/-!
# The coefficient set has one accumulation point

For positive limiting excess the coefficient is eventually constant.
Vanishing excess is equivalent to the maximizing step tending to
infinity. The multiplier sets may vary arbitrarily with the index.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

namespace Price

open Filter Topology

variable {p : Entry} {a : ℕ → Entry} {z : ℝ}

lemma size_bounds (hp : Admitted p) : 1/3 ≤ value p*p.2 ∧ value p*p.2 ≤ 2 := by
  obtain ⟨hl,h,hp'⟩ := bounds hp
  have he : (3:ℝ) ≤ p.2 := by exact_mod_cast hp'
  refine ⟨?_,(rate_cap hl p.2).trans (ratio_two hl)⟩
  unfold value
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < p.2 by linarith only [he])
  linarith only [he,rate_floor hl h]

lemma value_zero_iff (ha : ∀ n, Admitted (a n)) :
    Tendsto (fun n => value (a n)) atTop (𝓝 0) ↔
      Tendsto (fun n => (a n).2) atTop atTop := by
  constructor
  · intro hv
    apply tendsto_atTop.mpr
    intro M
    have hm : 0 < 1/(3*((M:ℝ)+1)) := by positivity
    obtain ⟨N,hn⟩ := Metric.tendsto_atTop.mp hv _ hm
    apply eventually_atTop.mpr
    refine ⟨N,fun n h => ?_⟩
    have hh := hn n h
    rw [Real.dist_eq,sub_zero,abs_of_pos (pos (ha n)),
      lt_div_iff₀ (by positivity)] at hh
    by_contra! he
    have ht : ((a n).2:ℝ) ≤ M := by exact_mod_cast he.le
    linarith only [mul_le_mul_of_nonneg_left ht (pos (ha n)).le,(size_bounds (ha n)).1,
      hh,pos (ha n)]
  intro hf
  have ht : Tendsto (fun n => (2:ℝ)/(a n).2) atTop (𝓝 0) := by
    have he := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp hf
    simpa only [Function.comp_def,mul_one_div,mul_zero] using he.const_mul (2:ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => (pos (ha n)).le) (fun n => ?_)
  have hp := (bounds (ha n)).2.2
  exact (le_div_iff₀ (Nat.cast_pos.mpr (show 0 < (a n).2 by omega))).mpr
    (size_bounds (ha n)).2

lemma eventual_key (ha : ∀ n, Admitted (a n)) (hz : 0 < z)
    (hv : Tendsto (fun n => value (a n)) atTop (𝓝 z)) :
    ∃ p, Admitted p ∧ z = value p ∧ ∀ᶠ n in atTop, key (a n) = key p := by
  let T := ⌈4/z⌉₊
  have ht : 0 < min (z/2) (spacing T/3) :=
    lt_min (by linarith only [hz]) (by linarith only [positive T])
  obtain ⟨N,hn⟩ := Metric.tendsto_atTop.mp hv _ ht
  have hb (n) (h : N ≤ n) : (a n).2 ≤ T := by
    have he := (lt_min_iff.mp (hn n h)).1
    rw [Real.dist_eq] at he
    have hh : z/2 < value (a n) := by linarith only [(abs_lt.mp he).1]
    have hm : ((a n).2:ℝ) ≤ 4/z := by
      apply (le_div_iff₀ hz).mpr
      linarith only [mul_le_mul_of_nonneg_right hh.le (Nat.cast_nonneg (a n).2),
        (size_bounds (ha n)).2]
    exact_mod_cast (show ((a n).2:ℝ) ≤ T from hm.trans (Nat.le_ceil _))
  have he (n) (h : N ≤ n) : key (a n) = key (a N) := by
    rcases distinct (ha n) (ha N) (hb n h) (hb N le_rfl) with he|he
    · exact he.1
    have h₀ := (lt_min_iff.mp (hn n h)).2
    have h₁ := (lt_min_iff.mp (hn N le_rfl)).2
    rw [Real.dist_eq] at h₀ h₁
    apply False.elim (he.2.not_gt _)
    apply abs_lt.mpr
    constructor <;> linarith only [(abs_lt.mp h₀).1,(abs_lt.mp h₁).1,(abs_lt.mp h₀).2,
      (abs_lt.mp h₁).2,positive T]
  refine ⟨a N,ha N,?_,eventually_atTop.mpr ⟨N,he⟩⟩
  have hk : Tendsto (fun n => value (a n)) atTop (𝓝 (value (a N))) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N,
      fun n h => ((value_eq_iff (ha n) (ha N)).mpr (he n h)).symm⟩)
  exact tendsto_nhds_unique hv hk

theorem alternatives (ha : ∀ n, Admitted (a n)) :
    Tendsto (fun n => value (a n)) atTop (𝓝 z) ↔
      (z = 0 ∧ Tendsto (fun n => (a n).2) atTop atTop) ∨
      ∃ p, Admitted p ∧ z = value p ∧ ∀ᶠ n in atTop, key (a n) = key p := by
  constructor
  · intro hv
    have he : 0 ≤ z := ge_of_tendsto' hv (fun n => (pos (ha n)).le)
    rcases he.eq_or_lt with rfl|he
    · exact Or.inl ⟨rfl,(value_zero_iff ha).mp hv⟩
    exact Or.inr (eventual_key ha he hv)
  rintro (⟨rfl,ht⟩|⟨p,hp,rfl,hk⟩)
  · exact (value_zero_iff ha).mpr ht
  exact tendsto_const_nhds.congr' (hk.mono fun n hn => ((value_eq_iff (ha n) hp).mpr hn).symm)

end Price

end Factor.Scalar

end
end TwoPrimeWindows.Returns
