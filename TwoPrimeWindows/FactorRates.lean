module
public import TwoPrimeWindows.FactorUpper

/-!
# The coefficient for a specified set of multipliers

Only two parameters enter the leading cost for simultaneous
prefixes. They are the smallest allowed multiplier and a maximizer
of an explicit rational function on the allowed set.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

variable {b h l n : ℕ} {A : Finset ℕ} {x : ℕ → Fin 1 → ℝ}

def ratio (l : ℕ) : ℝ := l/((l:ℝ)-1)

def rate (l h : ℕ) : ℝ := 2 + ratio l*((h:ℝ)-2)/(h*((h:ℝ)+1)+ratio l)

lemma ratio_one (hl : 2 ≤ l) : 1 ≤ ratio l := by
  have h : (2:ℝ) ≤ l := by exact_mod_cast hl
  rw [ratio,le_div_iff₀ (by linarith)]
  linarith

lemma ratio_two (hl : 2 ≤ l) : ratio l ≤ 2 := by
  have h : (2:ℝ) ≤ l := by exact_mod_cast hl
  rw [ratio,div_le_iff₀ (by linarith)]
  linarith

lemma ratio_step (hl : 2 ≤ l) : (ratio l-1)*(l:ℝ) = ratio l := by
  have h : (1:ℝ) < l := by exact_mod_cast hl
  have ht : (l:ℝ)-1 ≠ 0 := (sub_pos.mpr h).ne'
  unfold ratio
  field_simp [ht]
  ring

lemma rate_low (hl : 2 ≤ l) (hh : 2 ≤ h) : 2 ≤ rate l h := by
  have ht := sub_nonneg.mpr (show (2:ℝ) ≤ h by exact_mod_cast hh)
  have hr := zero_lt_one.trans_le (ratio_one hl)
  unfold rate
  exact le_add_of_nonneg_right (by positivity)

lemma rate_den (hl : 2 ≤ l) (h : ℕ) : 0 < h*((h:ℝ)+1)+ratio l :=
  add_pos_of_nonneg_of_pos (by positivity) (zero_lt_one.trans_le (ratio_one hl))

lemma rate_eq (hl : 2 ≤ l) (h : ℕ) :
    (rate l h-2)*(h*((h:ℝ)+1)+ratio l) = ratio l*((h:ℝ)-2) := by
  rw [rate,add_sub_cancel_left,div_mul_cancel₀ _ (rate_den hl h).ne']

theorem rate_high (hl : 2 ≤ l) (hh : 2 ≤ h) : rate l h ≤ 35/16 := by
  rcases hh.eq_or_lt with rfl|hh
  · norm_num [rate]
  have hp : (3:ℝ) ≤ h := by exact_mod_cast (show 3 ≤ h by omega)
  apply le_of_mul_le_mul_right _ (rate_den hl h)
  linarith only [rate_eq hl h,Weights.polynomial h,
    mul_le_mul_of_nonneg_right (ratio_two hl) (by linarith : 0 ≤ 16*(h:ℝ)-35)]

lemma rate_charge {C : ℝ} (hl : 2 ≤ l) (h : ℕ) (hc : rate l h ≤ C) :
    Weights.share (ratio l) h*h ≤ (C-2)*(h:ℝ)+C*Weights.share (ratio l) h := by
  have hn := mul_le_mul_of_nonneg_right hc (rate_den hl h).le
  unfold Weights.share
  field_simp
  linarith only [hn,rate_eq hl h]

lemma rate_exact : rate 2 5 = 35/16 := by norm_num [rate,ratio]

/-- The selected h maximizes the coefficient over the permitted
multipliers. There may be more than one maximizer. -/
structure Alphabet (A : Finset ℕ) (l h b : ℕ) : Prop where
  lo : 2 ≤ l
  least : l ∈ A
  best : h ∈ A
  greatest : b ∈ A
  bounds : ∀ a ∈ A, l ≤ a ∧ a ≤ b
  top : ∀ a ∈ A, rate l a ≤ rate l h

theorem alphabet_exists (ha : A.Nonempty) (hs : ∀ a ∈ A, 2 ≤ a) :
    ∃ l h b, Alphabet A l h b := by
  obtain ⟨l,hl,hl'⟩ := A.exists_min_image id ha
  obtain ⟨b,hb,hb'⟩ := A.exists_max_image id ha
  obtain ⟨h,hh,hh'⟩ := A.exists_max_image (rate l) ha
  exact ⟨l,h,b,hs _ hl,hl,hh,hb,fun a e => ⟨hl' a e,hb' a e⟩,hh'⟩

theorem Alphabet.coefficient (s : Alphabet A l h b) (o : Orbit x b)
    (ha : ∀ j, o.scale j ∈ A) : Weights.Rate o.scale (ratio l) (rate l h) := by
  have hh := s.lo.trans (s.bounds h s.best).1
  refine ⟨ratio_one s.lo,ratio_two s.lo,rate_low s.lo hh,
    (rate_high s.lo hh).trans (by norm_num),?_,fun j => rate_charge s.lo _ (s.top _ (ha j))⟩
  intro j
  have he : (l:ℝ) ≤ o.scale j := by exact_mod_cast (s.bounds _ (ha j)).1
  exact (ratio_step s.lo).symm.le.trans
    (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr (ratio_one s.lo)))

theorem alphabet_upper (hb : 5 ≤ b) (s : Alphabet A l h b) (o : Orbit x b)
    (ha : ∀ j, o.scale j ∈ A) :
    ∃ P : Finset ℕ, (P.card:ℝ) ≤ rate l h*(unitScale b/3) + b + 29 ∧
      ∀ n, Robust x b n P :=
  prefix_rate hb o (s.coefficient o ha)

theorem full_alphabet (hb : 5 ≤ b) : Alphabet (Icc 2 b) 2 5 b := by
  refine ⟨by decide,mem_Icc.mpr ⟨le_rfl,by omega⟩,mem_Icc.mpr ⟨by decide,hb⟩,
    mem_Icc.mpr ⟨by omega,le_rfl⟩,fun _ e => mem_Icc.mp e,fun _ e => ?_⟩
  rw [rate_exact]
  exact rate_high le_rfl (mem_Icc.mp e).1

end Factor.Scalar

end
end TwoPrimeWindows.Returns
