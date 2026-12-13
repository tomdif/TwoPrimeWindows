module
public import TwoPrimeWindows.ReturnPhase

/-!
# Carries on a bounded expanding orbit

Expansion is written using real lifts of the input coordinates. The
carried integers come from choosing a centered lift of each scalar
product. All separation and estimates are independent of integral shifts.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section
variable {d b H j B : ℕ} {x : ℕ → Fin d → ℝ} {k l : Frequency d}
  {S : Spectrum (Frequency d)}

structure Orbit (x : ℕ → Fin d → ℝ) (b : ℕ) where
  scale : ℕ → ℕ
  lo : ∀ j, 2 ≤ scale j
  hi : ∀ j, scale j ≤ b
  step : ∀ j i, x (j+1) i = scale j * x j i

structure Models (S : Spectrum (Frequency d)) (x : ℕ → Fin d → ℝ) (B : ℕ) : Prop where
  box : ∀ k ∈ S.modes, ∀ i, |(k i:ℝ)| ≤ B
  lower : ∀ k j, 4 * circleDist (dot k (x j)) ^ 2 ≤ S.signal k j
  upper : ∀ k j, S.signal k j ≤ 16 * circleDist (dot k (x j)) ^ 2

namespace Orbit

variable (o : Orbit x b)

lemma scale_bounds (j : ℕ) : (2:ℝ) ≤ o.scale j ∧ (o.scale j:ℝ) ≤ b :=
  ⟨by exact_mod_cast o.lo j,by exact_mod_cast o.hi j⟩

lemma next_dot (k : Frequency d) (j : ℕ) :
    dot k (x (j+1)) = (o.scale j:ℝ)*dot k (x j) := by
  unfold dot
  rw [mul_sum]
  exact sum_congr rfl (fun i _ => by rw [o.step]; ring)

def carry (k : Frequency d) (j : ℕ) : ℤ :=
  ⌊dot k (x (j+1))+1/2⌋ - (o.scale j:ℤ) * ⌊dot k (x j)+1/2⌋

lemma centered (k : Frequency d) (j : ℕ) :
    (o.carry k j:ℝ) =
      o.scale j * lift (dot k (x j)) - lift (dot k (x (j+1))) := by
  unfold carry lift
  rw [Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  linarith only [o.next_dot k j]

lemma carry_bound (k : Frequency d) (j : ℕ) : |o.carry k j| ≤ (b:ℤ) := by
  have he : |(o.carry k j:ℝ)| ≤ (b:ℝ) := by
    rw [o.centered]
    apply (abs_sub ..).trans
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (o.scale j))]
    have ha := mul_le_mul_of_nonneg_left (circleDist_max (dot k (x j)))
      (Nat.cast_nonneg (α:=ℝ) (o.scale j))
    have hh := circleDist_max (dot k (x (j+1)))
    unfold circleDist at ha hh
    obtain ⟨h₁,h₂⟩ := o.scale_bounds j
    linarith
  exact_mod_cast he

lemma jump (h : o.carry k j ≠ 0) :
    1 ≤ 2*(b:ℝ)*circleDist (dot k (x j)) := by
  have he : 1 ≤ |(o.carry k j:ℝ)| := by
    have hp : 1 ≤ |o.carry k j| := by
      have := abs_pos.mpr h
      omega
    exact_mod_cast hp
  rw [o.centered] at he
  apply le_trans
    (b:=2*(o.scale j:ℝ)*circleDist (dot k (x j))) _
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (o.scale_bounds j).2 (by norm_num)) (circleDist_nonneg _))
  have hu := he.trans (abs_sub ..)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (o.scale j))] at hu
  have hh := circleDist_max (dot k (x (j+1)))
  unfold circleDist at hh ⊢
  linarith only [hu,hh]

lemma jump_energy (h : o.carry k j ≠ 0) (hs : Models S x B) :
    1 ≤ (b:ℝ)^2 * S.signal k j := by
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (o.jump h) 2
  rw [one_pow] at he
  calc
    _ ≤ _ := he
    _ = (b:ℝ)^2 * (4*circleDist (dot k (x j))^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hs.lower ..) (sq_nonneg _)

lemma amplification (h : o.carry k j = o.carry l j) :
    2 * |lift (dot k (x j))-lift (dot l (x j))| ≤
      |lift (dot k (x (j+1)))-lift (dot l (x (j+1)))| := by
  have hw : lift (dot k (x (j+1)))-lift (dot l (x (j+1))) =
      (o.scale j:ℝ)*(lift (dot k (x j))-lift (dot l (x j))) := by
    have he := o.centered k j
    rw [h,o.centered] at he
    linarith only [he]
  rw [hw,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (o.scale j))]
  exact mul_le_mul_of_nonneg_right (o.scale_bounds j).1 (abs_nonneg _)

theorem common_carries (h : ∀ i < H, o.carry k (j+i) = o.carry l (j+i)) :
    |lift (dot k (x j))-lift (dot l (x j))| ≤ (1/2:ℝ)^H := by
  induction H generalizing j with
  | zero =>
    rw [pow_zero]
    apply (abs_sub ..).trans
    exact (add_le_add (circleDist_max _) (circleDist_max _)).trans (by norm_num)
  | succ H ih =>
    have h₀ := o.amplification (h 0 (Nat.succ_pos H))
    simp only [Nat.add_zero] at h₀
    have hh := ih (j:=j+1) (fun i hi => by
      rw [show j+1+i=j+(i+1) by omega]
      exact h (i+1) (Nat.succ_lt_succ hi))
    rw [pow_succ]
    linarith only [h₀,hh]

include o in
lemma small_step (h : 2*(b:ℝ)*circleDist (dot k (x j)) < 1) :
    circleDist (dot k (x j)) * 2 ≤ circleDist (dot k (x (j+1))) := by
  have he : o.carry k j = 0 := by
    by_contra hn
    exact (not_le.mpr h) (o.jump hn)
  have hh := o.centered k j
  rw [he,Int.cast_zero,eq_comm,sub_eq_zero] at hh
  unfold circleDist
  rw [← hh,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (o.scale j)),mul_comm _ (2:ℝ)]
  exact mul_le_mul_of_nonneg_right (o.scale_bounds j).1 (abs_nonneg _)

include o in
lemma upper_step (k : Frequency d) (j : ℕ) :
    circleDist (dot k (x (j+1))) ≤ (b:ℝ) * circleDist (dot k (x j)) := by
  rw [o.next_dot]
  have hx := (close_iff.mpr (le_refl (circleDist (dot k (x j))))).smul
    (a:=(o.scale j:ℤ)) (η:=(b:ℝ)) (by rw [Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (o.scale j))]; exact (o.scale_bounds j).2)
  rw [Int.cast_natCast] at hx
  exact close_iff.mp hx

end Orbit

lemma Models.diff (h : Models S x B) (k l : Frequency d) (j : ℕ) :
    S.signal (k-l) j ≤ 8*(S.signal k j + S.signal l j) := by
  have ht := (dot_distance_sub k l (x j)).trans (abs_sub ..)
  have hs : circleDist (dot (k-l) (x j)) ≤
      circleDist (dot k (x j)) + circleDist (dot l (x j)) := ht
  apply (h.upper ..).trans
  have hw := pow_le_pow_left₀ (circleDist_nonneg _) hs 2
  nlinarith only [hw,h.lower k j,h.lower l j,
    sq_nonneg (circleDist (dot k (x j))-circleDist (dot l (x j)))]

end
end TwoPrimeWindows.Returns
