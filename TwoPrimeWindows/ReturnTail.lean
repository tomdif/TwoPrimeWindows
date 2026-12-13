module
public import TwoPrimeWindows.ReturnAverage

/-!
# Decay of the short average

All estimates here are finite. Bernoulli's inequality gives a factor
of one half in each block of r squared powers of cosine squared.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Trig
variable {r D B M : ℕ} {t : ℝ}

lemma sq_le_two_pow {n : ℕ} (h : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith only [ih,Nat.mul_le_mul_left n hn,hn]

lemma halve (r : ℕ) (hr : 1 ≤ r) : (1 - 1/(r:ℝ)^2)^(r^2) ≤ 1/2 := by
  have h : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hp : (0:ℝ) < r := by linarith
  have hl : 0 ≤ 1 - 1/(r:ℝ)^2 := sub_nonneg.mpr
    ((div_le_one (by positivity)).mpr (one_le_pow₀ h))
  have hh : 2 ≤ (1 + 1/(r:ℝ)^2)^(r^2) := by
    refine le_trans ?_ (one_add_mul_le_pow (by
      have : 0 ≤ 1/(r:ℝ)^2 := by positivity
      linarith) (r^2))
    rw [Nat.cast_pow,mul_one_div,div_self (by positivity)]
    norm_num
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  apply le_trans (mul_le_mul_of_nonneg_left hh (pow_nonneg hl _))
  rw [← mul_pow]
  apply pow_le_one₀ (mul_nonneg hl (by positivity))
  nlinarith only [sq_nonneg (1/(r:ℝ)^2)]

def width (r D : ℕ) := 16 * r^4 * D

lemma decay (hr : 1 ≤ r) (hd : 1 ≤ D) :
    (width r D + 1 : ℝ) * (1 - 1/(r:ℝ)^2)^(width r D) ≤ (1/2:ℝ)^D := by
  let z := 8*r^2*D
  have hz : 8*r^2 ≤ z := Nat.le_mul_of_pos_right _ hd
  have h1 : 1 ≤ r^2 := one_le_pow₀ hr
  have h2 : D ≤ z := Nat.le_mul_of_pos_left _ (by omega : 0 < 8*r^2)
  have he : width r D = 2*r^2*z := by unfold z width; ring
  have hb : width r D + 1 ≤ 2^z := by
    apply le_trans _ (sq_le_two_pow (by omega : 4 ≤ z))
    rw [he]
    nlinarith only [show 2*r^2 + 1 ≤ z by omega,show 1 ≤ z by omega]
  have hl : (width r D + 1 : ℝ) ≤ 2^z := by exact_mod_cast hb
  have ht : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hp : (0:ℝ) < r := by linarith
  have h0 : 0 ≤ 1 - 1/(r:ℝ)^2 := sub_nonneg.mpr
    ((div_le_one (by positivity)).mpr (one_le_pow₀ ht))
  have hh : (1 - 1/(r:ℝ)^2)^(width r D) ≤ (1/2:ℝ)^(z+z) := by
    rw [show width r D = r^2 * (z+z) by rw [he]; ring,pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg h0 _) (halve r hr) _
  apply le_trans (mul_le_mul hl hh (pow_nonneg h0 _) (by positivity))
  rw [pow_add,← mul_assoc,← mul_pow,show (2:ℝ)*(1/2)=1 by norm_num,one_pow,one_mul]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h2

lemma short_shift (hr : 1 ≤ r) {i j : ℕ} (hi : i < M) (hj : j < M) :
    |(i:ℝ)/↑(4*r*M) - (j:ℝ)/↑(4*r*M)| ≤ 1/(2*r:ℝ) := by
  have h0 : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hm : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have ha : |(i:ℝ)-j| ≤ 2*M := by
    exact_mod_cast (show |(i:ℤ)-j| ≤ 2*(M:ℤ) by rw [abs_le]; omega)
  rw [← sub_div,abs_div]
  push_cast
  rw [abs_of_pos (by positivity : 0 < 4*(r:ℝ)*M)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  convert mul_le_mul_of_nonneg_right ha (show (0:ℝ) ≤ 2*r by positivity) using 1
  ring

lemma phi_tail (B : ℕ) (hr : 1 ≤ r) (ht : 1/(r:ℝ) ≤ circleDist t)
    {u : ℝ} (hu : |u| ≤ 1/(2*r:ℝ)) :
    phi B (t+u) ≤ (1 - 1/(r:ℝ)^2)^B := by
  have hp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hc : Close (1/(2*r:ℝ)) u := ⟨0,by simpa only [Int.cast_zero,sub_zero] using hu⟩
  have hl := close_iff.mp ((close_iff.mpr (le_refl (circleDist (t+u)))).sub hc)
  rw [add_sub_cancel_right] at hl
  have h : 1/(r:ℝ) ≤ 2 * circleDist (t+u) := by
    rw [show (1:ℝ)/(2*r) = (1/r)/2 by ring] at hl
    linarith only [ht,hl]
  have hs := pow_le_pow_left₀ (by positivity) h 2
  rw [div_pow,one_pow] at hs
  have hw := (sinSq_bounds (t+u)).1
  unfold sinSq at hw
  apply pow_le_pow_left₀ (sq_nonneg _)
  linarith only [hs,hw,Real.sin_sq_add_cos_sq (Real.pi*(t+u))]

lemma grid_count (hr : 1 ≤ r) (B : ℕ) : B < 4*r*(B+1) :=
  lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ (by omega))

lemma average_tail (B : ℕ) (hr : 1 ≤ r) (ht : 1/(r:ℝ) ≤ circleDist t) :
    average B (4*r*(B+1)) (B+1) t ≤ (B+1:ℝ) * (1 - 1/(r:ℝ)^2)^B := by
  let M := B+1
  let Q := 4*r*M
  let W := (1 - 1/(r:ℝ)^2)^B
  have hq : B < Q := grid_count hr B
  have hm : 0 < M := by unfold M; omega
  have hu (j : ℕ) (hj : j ∈ range M) :
      (∑ i ∈ range M, phi B (t + ((i:ℝ)/Q - (j:ℝ)/Q))) ≤ (M:ℝ) * W := by
    have hx := sum_le_sum (s:=range M) (fun i hi =>
      phi_tail B hr ht (short_shift hr (mem_range.mp hi) (mem_range.mp hj)))
    simpa only [sum_const,card_range,nsmul_eq_mul] using hx
  rw [average,div_le_iff₀ (normFactor_pos hq hm)]
  apply le_trans (sum_le_sum hu)
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm (M:ℝ) ((M:ℝ)*W)]
  have hnorm : (M:ℝ) ≤ normFactor B Q M :=
    le_mul_of_one_le_right (by positivity) (norm_lower hq)
  have h0 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hp : (0:ℝ) < r := by linarith
  have hw : 0 ≤ W := pow_nonneg (sub_nonneg.mpr
    ((div_le_one (by positivity)).mpr (one_le_pow₀ h0))) _
  have hm' : (M:ℝ) = B+1 := by simp [M]
  apply le_trans (mul_le_mul_of_nonneg_left hnorm (mul_nonneg (Nat.cast_nonneg _) hw))
  rw [hm']

end Trig

end
end TwoPrimeWindows.Returns
