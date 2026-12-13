module
public import TwoPrimeWindows.FactorEleven

/-!
# The cost of covering every prefix

The same formula applies across splitting rules. For the fixed-length
side even the set of multipliers can change, as long as its endpoints
are unchanged. The linear lower bound holds for every allowed set,
including a single multiplier.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

variable {l h h' b : ℕ} {A A' : Finset ℕ}

def gapCenter (l h b : ℕ) :=
  (rate l h - 2)*((b:ℝ)^2/3) + (3-ratio l)*b/3

lemma gap_eq (l h b : ℕ) :
    gapCenter l h b = rate l h*((b:ℝ)^2/3) - fixedCenter l b := by
  unfold gapCenter fixedCenter baseline
  ring

lemma end_rate (hl : 2 ≤ l) (b : ℕ) :
    (b:ℝ)-2 < gapCenter l b b ∧ gapCenter l b b ≤ b := by
  have hp := zero_lt_one.trans_le (ratio_one hl)
  have hh := rate_den hl b
  have hx : ((b:ℝ)-gapCenter l b b)*(b*((b:ℝ)+1)+ratio l) =
      ratio l*b*(3*b+ratio l)/3 := by
    unfold gapCenter
    linarith only [congrArg (· * (b:ℝ)^2) (rate_eq hl b)]
  have hr : ratio l*b*(3*b+ratio l) ≤ 2*(b:ℝ)*(3*b+2) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (ratio_two hl) (Nat.cast_nonneg _))
      (by linarith only [ratio_two hl]) (by positivity) (by positivity)
  constructor
  · apply lt_of_mul_lt_mul_right _ hh.le
    linarith only [hr,hx,hp,Nat.cast_nonneg (α:=ℝ) b]
  apply le_of_mul_le_mul_right _ hh
  linarith only [hx,show 0 ≤ ratio l*b*(3*b+ratio l) by positivity]

lemma gap_over_end (hl : 2 ≤ l) (h b : ℕ) :
    (b:ℝ)+(rate l h-rate l b)*((b:ℝ)^2/3)-2 < gapCenter l h b ∧
      gapCenter l h b ≤ b+(rate l h-rate l b)*((b:ℝ)^2/3) := by
  have hh := end_rate hl b
  unfold gapCenter at hh ⊢
  constructor <;> linarith only [hh.1,hh.2]

variable (R S : Rule)

theorem gap_window (hb : 5 ≤ b) (s : Alphabet A l h b) (s' : Alphabet A' l h' b) :
    gapCenter l h b - 24 ≤ (H R A b:ℝ) - F S A' b ∧
      (H R A b:ℝ) - F S A' b < gapCenter l h b + 18 := by
  have hi := abs_le.mp (prefix_eleven R hb s)
  have hf := fixed_window S hb s'
  rw [gap_eq]
  constructor <;> linarith only [hi.1,hi.2,hf.1,hf.2]

theorem gap_from_end (hb : 5 ≤ b) (s : Alphabet A l h b) (s' : Alphabet A' l h' b) :
    (b:ℝ)+(rate l h-rate l b)*((b:ℝ)^2/3)-26 < (H R A b:ℝ) - F S A' b ∧
      (H R A b:ℝ) - F S A' b < b+(rate l h-rate l b)*((b:ℝ)^2/3)+18 := by
  have ht := gap_over_end s.lo h b
  have he := gap_window R S hb s s'
  constructor <;> linarith only [he.1,he.2,ht.1,ht.2]

theorem linear_gap (hb : 5 ≤ b) (s : Alphabet A l h b) (s' : Alphabet A' l h' b) :
    F S A' b + b ≤ H R A b + 25 := by
  have hh : (F S A' b:ℝ) + b < H R A b + (26:ℝ) := by
    linarith only [(gap_from_end R S hb s s').1,
      mul_le_mul_of_nonneg_right (s.top b s.greatest) (sq_nonneg (b:ℝ))]
  have he : F S A' b + b < H R A b + 26 := by exact_mod_cast hh
  omega

theorem universal_separation (hb : 26 ≤ b) (s : Alphabet A l h b) :
    F S A b < H R A b := by
  have := linear_gap R S (by omega) s s
  omega

theorem full_gap_window (hb : 5 ≤ b) :
    (b:ℝ)^2/16 + b/3 - 24 ≤ (H R (Icc 2 b) b:ℝ) - F S (Icc 2 b) b ∧
      (H R (Icc 2 b) b:ℝ) - F S (Icc 2 b) b < (b:ℝ)^2/16 + b/3 + 18 := by
  have hh := gap_window R S hb (full_alphabet hb) (full_alphabet hb)
  rwa [show gapCenter 2 5 b = (b:ℝ)^2/16 + b/3 by
    rw [gapCenter,rate_exact,show ratio 2 = 2 by norm_num [ratio]]
    ring] at hh

theorem full_separation (hb : 18 ≤ b) : F S (Icc 2 b) b < H R (Icc 2 b) b := by
  have he : (18:ℝ) ≤ b := by exact_mod_cast hb
  have hi : (F S (Icc 2 b) b:ℝ) < H R (Icc 2 b) b := by
    nlinarith only [(full_gap_window R S (by omega : 5 ≤ b)).1,he]
  exact_mod_cast hi

end Factor.Scalar

end
end TwoPrimeWindows.Returns
