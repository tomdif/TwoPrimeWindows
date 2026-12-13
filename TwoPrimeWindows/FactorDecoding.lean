module
public import TwoPrimeWindows.FactorJoint

/-!
# Exact resolution with both cost intervals

Failure of the sufficient condition admits common real observations
for the two largest consecutive diagonal entries. The result concerns
the information in the proved bounds. Identical integer optima do not
follow from an overlap of these intervals.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

namespace Price

variable {T i b : ℕ}

lemma small_ceiling (ht : 9 ≤ T) (hs : jointGap T*(b:ℝ)^2 ≤ 66) :
    (b:ℝ) ≤ 12*T := by
  have hv := (mul_le_mul_of_nonneg_right (joint_lo ht)
    (sq_nonneg (b:ℝ))).trans hs
  have hp : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  unfold apart at hv
  field_simp at hv
  nlinarith only [hv,sq_nonneg (T:ℝ),hp,Nat.cast_nonneg (α:=ℝ) b]

lemma fixed_delta (hi : 8 ≤ i) (b : ℕ) :
    fixedCenter i b - fixedCenter (i+1) b =
      (b:ℝ)/(3*((i:ℝ)-1)*i) := by
  have hp : (1:ℝ) < i := by exact_mod_cast (show 1 < i by omega)
  have he := sub_pos.mpr hp
  have hn := zero_lt_one.trans hp
  unfold fixedCenter ratio
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  field_simp
  ring

lemma common_fixed (hi : 8 ≤ i) (hb : (b:ℝ) ≤ 12*(i+1:ℝ)) :
    FixedFits b (fixedCenter (i+1) b) (i,i) := by
  have hp : (8:ℝ) ≤ i := by exact_mod_cast hi
  have he : (0:ℝ) < i-1 := by linarith only [hp]
  have hn : (0:ℝ) < i := by linarith only [hp]
  have hv : fixedCenter i b - fixedCenter (i+1) b ≤ 1 := by
    rw [fixed_delta hi,div_le_iff₀ (by positivity)]
    nlinarith only [hb,hp]
  have hx : 0 ≤ fixedCenter i b - fixedCenter (i+1) b := by
    rw [fixed_delta hi]
    positivity
  simp only [FixedFits]
  constructor <;> linarith only [hv,hx]

lemma common_prefix (hi : 8 ≤ i) (hs : jointGap (i+1)*(b:ℝ)^2 ≤ 66) :
    ∃ y, Fits b 11 y (i,i) ∧ Fits b 11 y (i+1,i+1) := by
  apply midpoint
  · rw [diagonal_eq (by omega),diagonal_eq (by omega),← joint_succ]
    linarith only [hs]
  rw [diagonal_eq (by omega),diagonal_eq (by omega)]
  exact diagonal_mono hi (by omega)

lemma admitted_diagonal (hi : 8 ≤ i) : Admitted (i,i) :=
  Or.inr (Or.inr (Or.inr ⟨by change 5 ≤ i; omega,rfl⟩))

theorem joint_necessary (ht : 9 ≤ T) (hr : JointResolution T b) :
    66 < jointGap T*(b:ℝ)^2 := by
  by_contra! hs
  have hb := small_ceiling ht hs
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
  rw [Nat.cast_succ] at hb
  have hi : 8 ≤ i := by omega
  obtain ⟨y,hp,hq⟩ := common_prefix hi hs
  have hh : FixedFits b (fixedCenter (i+1) b) (i+1,i+1) := by
    simp only [FixedFits]
    constructor <;> linarith
  have hk := (hr _ _ (admitted_diagonal hi) (admitted_diagonal (i:=i+1) (by omega))
    (Nat.le_succ i) le_rfl _ _ (common_fixed hi hb) hh hp hq).1
  exact Nat.ne_of_lt (Nat.lt_succ_self i) hk

theorem joint_resolution_iff (ht : 9 ≤ T) (hb : 666 ≤ b) :
    JointResolution T b ↔ 66 < jointGap T*(b:ℝ)^2 :=
  ⟨joint_necessary ht,joint_sufficient hb⟩

theorem joint_inverse {A A' : Finset ℕ} {l h l' h' : ℕ} (R S U V : Rule)
    (hb : 666 ≤ b) (s : Alphabet A l h b) (s' : Alphabet A' l' h' b)
    (hu : h ≤ T) (hv : h' ≤ T) (ht : 66 < jointGap T*(b:ℝ)^2)
    (hf : F R A b = F S A' b) (he : H U A b = H V A' b) :
    l = l' ∧ rate l h = rate l' h' := by
  have hb' : 5 ≤ b := by omega
  have hy : Fits b 11 (H U A b) (l',h') := by
    rw [he]
    exact prefix_eleven V hb' s'
  have hx : FixedFits b (F R A b) (l',h') := by
    rw [hf]
    exact fixed_window S hb' s'
  have hh := joint_sufficient hb ht (l,h) (l',h') (admitted hb' s) (admitted hb' s') hu hv _ _
    (fixed_window R hb' s) hx (prefix_eleven U hb' s) hy
  exact ⟨hh.1,sub_left_inj.mp hh.2⟩

end Price

end Factor.Scalar

end
end TwoPrimeWindows.Returns
