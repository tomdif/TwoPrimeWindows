module
public import TwoPrimeWindows.FactorResolution
public import TwoPrimeWindows.FactorDiagonal

/-!
# Decoding two costs together

The cost for a specified length distinguishes small minima, removing
the exceptional cross-family comparisons for the prefix observation.
The two observations may use different splitting rules.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

namespace Price

variable {T b i j : ℕ} {p q : Entry} {x y : ℝ}

def FixedFits (b : ℕ) (x : ℝ) (p : Entry) :=
  fixedCenter p.1 b - 7 < x ∧ x ≤ fixedCenter p.1 b + 13

def JointResolution (T b : ℕ) :=
  ∀ p q : Entry, Admitted p → Admitted q → p.2 ≤ T → q.2 ≤ T →
    ∀ x y, FixedFits b x p → FixedFits b x q → Fits b 11 y p → Fits b 11 y q →
      p.1 = q.1 ∧ value p = value q

lemma ratio_small (hi : 2 ≤ i) (hu : i ≤ 3) (hj : i < j) :
    1/6 ≤ ratio i - ratio j := by
  rcases (show i = 2 ∨ i = 3 by omega) with rfl|rfl
  · have h : (3:ℝ) ≤ j := by exact_mod_cast (show 3 ≤ j by omega)
    have hh : ratio j ≤ 3/2 := by
      rw [ratio,div_le_iff₀ (by linarith only [h])]
      linarith only [h]
    linarith only [hh,show ratio 2 = 2 by norm_num [ratio]]
  have h : (4:ℝ) ≤ j := by exact_mod_cast (show 4 ≤ j by omega)
  have hh : ratio j ≤ 4/3 := by
    rw [ratio,div_le_iff₀ (by linarith only [h])]
    linarith only [h]
  linarith only [hh,show ratio 3 = 3/2 by norm_num [ratio]]

lemma minimum_order (hb : 360 ≤ b) (hp : Admitted p)
    (hx : FixedFits b x p) (hx' : FixedFits b x q) (hl : p.1 ≤ 3) : q.1 ≤ p.1 := by
  by_contra! he
  have ht : (360:ℝ) ≤ b := by exact_mod_cast hb
  have h := mul_le_mul_of_nonneg_right (ratio_small (bounds hp).1 hl he)
    (Nat.cast_nonneg (α:=ℝ) b)
  unfold FixedFits fixedCenter at hx hx'
  linarith only [hx.1,hx'.2,h,ht]

lemma minimum_small (hb : 360 ≤ b) (hp : Admitted p) (hq : Admitted q)
    (hx : FixedFits b x p) (hx' : FixedFits b x q) (hl : p.1 ≤ 3) : p.1 = q.1 := by
  have he := minimum_order hb hp hx hx' hl
  exact le_antisymm (minimum_order hb hq hx' hx (he.trans hl)) he

lemma restore (hp : 4 ≤ p.1) : p.1 = if (key p).1 = 3 then 6 else (key p).1 := by
  rcases p with ⟨l,h⟩
  simp only [key,Prod.mk.injEq] at *
  split_ifs <;> omega

lemma joint_keys (hp : Admitted p) (hq : Admitted q) (ht : p.2 ≤ T) (hu : q.2 ≤ T)
    (h₂ : p.1 = 2 ↔ q.1 = 2) (hi : |value p-value q| < 1/6713)
    (hj : |value p-value q| < jointGap T) : key p = key q := by
  by_cases ha : Initial p
  · by_cases he : Initial q
    · exact of_not_not fun hh => hi.not_ge (initial_keys ha he hh)
    exact (hi.not_ge ((initial_separation ha hq he).trans (le_abs_self _))).elim
  by_cases he : Initial q
  · rw [abs_sub_comm] at hi
    exact (hi.not_ge ((initial_separation he hp ha).trans (le_abs_self _))).elim
  rcases p with ⟨a,i⟩
  rcases q with ⟨b,j⟩
  have hp' := (split hp).resolve_left ha
  have hq' := (split hq).resolve_left he
  simp only at hp' hq' ht hu h₂
  rcases hp' with ⟨rfl,ha'⟩|⟨ha',hf⟩ <;> rcases hq' with ⟨rfl,he'⟩|⟨he',hg⟩
  · rcases lt_trichotomy i j with h|rfl|h
    · exact (hj.not_ge ((doubled_gap ha' h hu).trans (le_abs_self _))).elim
    · rfl
    rw [abs_sub_comm] at hj
    exact (hj.not_ge ((doubled_gap he' h ht).trans (le_abs_self _))).elim
  · omega
  · omega
  subst i j
  rcases lt_trichotomy a b with h|rfl|h
  · exact (hj.not_ge ((diagonal_gap ha' h hu).trans (le_abs_self _))).elim
  · rfl
  rw [abs_sub_comm] at hj
  exact (hj.not_ge ((diagonal_gap he' h ht).trans (le_abs_self _))).elim

theorem joint_sufficient (hb : 666 ≤ b) (hs : 66 < jointGap T*(b:ℝ)^2) :
    JointResolution T b := by
  intro p q hp hq ht hu x y hx hx' hy hy'
  have hb' : (666:ℝ) ≤ b := by exact_mod_cast hb
  have bh : 360 ≤ b := by omega
  have hb₀ : 0 < (b:ℝ)^2 := by nlinarith only [hb']
  have hc (hl : p.1 ≤ 3) := minimum_small bh hp hq hx hx' hl
  have hd (hl : q.1 ≤ 3) := minimum_small bh hq hp hx' hx hl
  have he : p.1 = 2 ↔ q.1 = 2 := by
    constructor
    · intro h
      exact (hc (by omega)).symm.trans h
    intro h
    exact (hd (by omega)).symm.trans h
  have hk : key p = key q := by
    apply joint_keys hp hq ht hu he
    · apply lt_of_mul_lt_mul_right _ hb₀.le
      exact (shared hy hy').trans_lt (by nlinarith only [hb'])
    apply lt_of_mul_lt_mul_right _ hb₀.le
    exact (shared hy hy').trans_lt (by linarith only [hs])
  refine ⟨?_,(value_eq_iff hp hq).mpr hk⟩
  rcases le_or_gt p.1 3 with h|h
  · exact hc h
  rcases le_or_gt q.1 3 with h'|h'
  · exact (hd h').symm
  rw [restore h,restore h',hk]

end Price

end Factor.Scalar

end
end TwoPrimeWindows.Returns
