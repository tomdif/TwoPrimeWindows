module
public import TwoPrimeWindows.FactorRates

/-!
# Comparing multipliers by an integer test

For u < v the smaller multiplier has at least the larger rate just
when (u−2)(v−2) ≥ 8. A tie needs equality and minimum multiplier two.
The ordering to either side of five follows without optimization over
the entire set.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

variable {A : Finset ℕ} {l u v h b m : ℕ}

lemma ratio_gt (hl : 2 ≤ l) : 1 < ratio l := by
  have h : (2:ℝ) ≤ l := by exact_mod_cast hl
  rw [ratio,lt_div_iff₀ (by linarith only [h])]
  linarith

lemma ratio_eq_two (hl : 2 ≤ l) : ratio l = 2 ↔ l = 2 := by
  constructor
  · intro h
    have he := ratio_step hl
    rw [h] at he
    exact_mod_cast (show (l:ℝ) = 2 by linarith only [he])
  rintro rfl
  norm_num [ratio]

lemma ordered_rate (hl : 2 ≤ l) (huv : u < v) :
    rate l v ≤ rate l u ↔ 6+ratio l ≤ ((u:ℝ)-2)*((v:ℝ)-2) := by
  have hp : 0 < ratio l*((v:ℝ)-u) := mul_pos (zero_lt_one.trans_le (ratio_one hl))
    (sub_pos.mpr (by exact_mod_cast huv))
  rw [rate,rate,add_le_add_iff_left,div_le_div_iff₀ (rate_den hl v) (rate_den hl u)]
  conv_rhs => rw [← mul_le_mul_iff_right₀ hp]
  constructor <;> intro he <;> linarith only [he]

lemma ordered_tie (hl : 2 ≤ l) (huv : u < v) :
    rate l v = rate l u ↔ 6+ratio l = ((u:ℝ)-2)*((v:ℝ)-2) := by
  have hp : 0 < ratio l*((v:ℝ)-u) := mul_pos (zero_lt_one.trans_le (ratio_one hl))
    (sub_pos.mpr (by exact_mod_cast huv))
  rw [rate,rate,add_right_inj,div_eq_div_iff (rate_den hl v).ne' (rate_den hl u).ne']
  conv_rhs => rw [← mul_right_inj' hp.ne']
  constructor <;> intro he <;> linarith only [he]

theorem rate_compare (hl : 2 ≤ l) (hu : 2 ≤ u) (huv : u < v) :
    rate l v ≤ rate l u ↔ 8 ≤ (u-2)*(v-2) := by
  have he : (↑((u-2)*(v-2)) : ℝ) = ((u:ℝ)-2)*((v:ℝ)-2) := by
    rw [Nat.cast_mul,Nat.cast_sub hu,Nat.cast_sub (hu.trans huv.le)]
    norm_num
  rw [ordered_rate hl huv,← he]
  constructor
  · intro ha
    have hh : (7:ℝ) < ↑((u-2)*(v-2)) := by linarith only [ha,ratio_gt hl]
    exact (show 7 < (u-2)*(v-2) by exact_mod_cast hh)
  intro ha
  have hh : (8:ℝ) ≤ ↑((u-2)*(v-2)) := by exact_mod_cast ha
  linarith only [hh,ratio_two hl]

theorem rate_tie (hl : 2 ≤ l) (hu : 2 ≤ u) (huv : u < v) :
    rate l v = rate l u ↔ l = 2 ∧ (u-2)*(v-2) = 8 := by
  have he : (↑((u-2)*(v-2)) : ℝ) = ((u:ℝ)-2)*((v:ℝ)-2) := by
    rw [Nat.cast_mul,Nat.cast_sub hu,Nat.cast_sub (hu.trans huv.le)]
    norm_num
  constructor
  · intro hh
    have ht : (8:ℝ) ≤ ↑((u-2)*(v-2)) := by
      exact_mod_cast (rate_compare hl hu huv).mp hh.le
    rw [ordered_tie hl huv,← he] at hh
    refine ⟨(ratio_eq_two hl).mp (by linarith only [hh,ht,ratio_two hl]),?_⟩
    exact_mod_cast (show (↑((u-2)*(v-2)) : ℝ) = 8 by linarith only [hh,ht,ratio_two hl])
  rintro ⟨rfl,h⟩
  rw [ordered_tie hl huv,← he,h]
  norm_num [ratio]

theorem rate_up (hl : 2 ≤ l) (hu : 2 ≤ u) (huv : u < v) (hv : v ≤ 5) :
    rate l u < rate l v := by
  apply lt_of_not_ge
  rw [rate_compare hl hu huv]
  have hh := Nat.mul_le_mul (show u-2 ≤ 2 by omega) (show v-2 ≤ 3 by omega)
  omega

theorem rate_down (hl : 2 ≤ l) (hu : 5 ≤ u) (huv : u ≤ v) :
    rate l v ≤ rate l u := by
  rcases huv.eq_or_lt with rfl|ht
  · exact le_rfl
  apply (rate_compare hl (by omega) ht).mpr
  exact le_trans (by decide : 8 ≤ 3*4)
    (Nat.mul_le_mul (by omega) (by omega))

/-- The first permitted multiplier greater than two. -/
structure FirstLarge (A : Finset ℕ) (m : ℕ) : Prop where
  mem : m ∈ A
  above : 3 ≤ m
  least : ∀ a ∈ A, 3 ≤ a → m ≤ a

theorem Alphabet.first (hb : 5 ≤ b) (s : Alphabet A l h b) :
    ∃ m, FirstLarge A m := by
  let U := A.filter fun a => 3 ≤ a
  have ht : b ∈ U := mem_filter.mpr ⟨s.greatest,by omega⟩
  have he : U.Nonempty := ⟨b,ht⟩
  have hh := mem_filter.mp (min'_mem U he)
  exact ⟨_,hh.1,hh.2,fun _ ha hu => min'_le _ _ (mem_filter.mpr ⟨ha,hu⟩)⟩

lemma FirstLarge.cases (s : Alphabet A l h b) (f : FirstLarge A m) :
    l = 2 ∨ l = m := by
  rcases s.lo.eq_or_lt with he|he
  · exact Or.inl he.symm
  exact Or.inr (le_antisymm (s.bounds m f.mem).1 (f.least l s.least he))

theorem FirstLarge.peak (s : Alphabet A l h b) (f : FirstLarge A m) (hm : 5 ≤ m) :
    Alphabet A l m b := by
  refine ⟨s.lo,s.least,f.mem,s.greatest,s.bounds,?_⟩
  intro a ha
  rcases (s.lo.trans (s.bounds a ha).1).eq_or_lt with rfl|he
  · rw [show rate l 2 = 2 by norm_num [rate]]
    exact rate_low s.lo (by omega)
  exact rate_down s.lo hm (f.least a ha he)

theorem Alphabet.large_minimum (s : Alphabet A l h b) (hl : 5 ≤ l) :
    Alphabet A l l b := by
  exact ⟨s.lo,s.least,s.least,s.greatest,s.bounds,
    fun a ha => rate_down s.lo hl (s.bounds a ha).1⟩

end Factor.Scalar

end
end TwoPrimeWindows.Returns
