module
public import TwoPrimeWindows.ReturnKernel

/-!
# A one-dimensional positive kernel with finite support

Start with an even power of a cosine. Its complete grid sum is
constant by geometric summation. This also bounds the normalizing
factor for a shorter average of translates.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset Real ComplexConjugate
noncomputable section

namespace Trig
variable {B Q r D : ℕ} {k : ℤ} {t : ℝ}

def band (B : ℕ) : Finset ℤ := (range (2*B+1)).image (fun j : ℕ => (j:ℤ)-B)

def phi (B : ℕ) (t : ℝ) : ℝ := (Real.cos (π*t)^2)^B

def coeff (B : ℕ) (k : ℤ) : ℝ := ((2*B).choose (k+B).toNat : ℝ) / 2^(2*B)

lemma zero_mem (B : ℕ) : 0 ∈ band B :=
  mem_image.mpr ⟨B,mem_range.mpr (by omega),sub_self _⟩

lemma mem_bounds (h : k ∈ band B) : |(k:ℝ)| ≤ B := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  have h0 := mem_range.mp hj
  have : |(j:ℤ)-B| ≤ B := abs_le.mpr ⟨by omega,by omega⟩
  exact_mod_cast this

lemma phi_nonneg (B : ℕ) (t : ℝ) : 0 ≤ phi B t := pow_nonneg (sq_nonneg _) _

@[simp] lemma phi_zero (B : ℕ) : phi B 0 = 1 := by simp [phi]

lemma coeff_nonneg (B : ℕ) (k : ℤ) : 0 ≤ coeff B k := by
  unfold coeff
  positivity

lemma wave_term (t : ℝ) {j : ℕ} (h : j ≤ 2*B) :
    wave (t/2)^j * wave (-(t/2))^(2*B-j) = wave (↑((j:ℤ)-B)*t) := by
  rw [← wave_nat_mul,← wave_nat_mul,← wave_add,Nat.cast_sub h]
  congr 1
  push_cast
  ring

lemma phi_expansion (B : ℕ) (t : ℝ) :
    (phi B t : ℂ) = ∑ k ∈ band B, ↑(coeff B k) * wave (k*t) := by
  have hi : Set.InjOn (fun j : ℕ => (j:ℤ)-B) ↑(range (2*B+1)) := by
    intro a _ b _ h
    simp only [sub_left_inj,Int.natCast_inj] at h
    exact h
  rw [band,sum_image hi]
  have he : ((phi B t : ℝ) : ℂ) = (wave (t/2) + wave (-(t/2)))^(2*B) / 2^(2*B) := by
    rw [wave_half,phi,← pow_mul,Complex.ofReal_pow,mul_pow]
    field_simp
  rw [he,add_pow,sum_div]
  refine sum_congr rfl fun j hj => ?_
  rw [wave_term t (Nat.le_of_lt_succ (mem_range.mp hj)),coeff,sub_add_cancel,Int.toNat_natCast]
  push_cast
  ring

lemma wave_ne_one (h : |(k:ℝ)| < Q) (hk : k ≠ 0) : wave ((k:ℝ)/Q) ≠ 1 := by
  intro he
  obtain ⟨n,hn⟩ := (wave_eq_one_iff _).mp he
  have hq := (abs_nonneg _).trans_lt h
  have hn1 : |(n:ℝ)| < 1 := by
    rw [← hn,abs_div,abs_of_pos hq]
    exact (div_lt_one hq).mpr h
  have hz : |n| < 1 := by exact_mod_cast hn1
  have : n = 0 := by
    have := abs_lt.mp hz
    omega
  rw [this,Int.cast_zero] at hn
  exact hk (by exact_mod_cast (div_eq_zero_iff.mp hn).resolve_right hq.ne')

lemma wave_grid (h : |(k:ℝ)| < Q) (hk : k ≠ 0) :
    ∑ i ∈ range Q, wave ((k:ℝ)*((i:ℝ)/Q)) = 0 := by
  have hq := (abs_nonneg _).trans_lt h
  have hw (i : ℕ) : wave ((k:ℝ)*((i:ℝ)/Q)) = wave ((k:ℝ)/Q)^i := by
    rw [← wave_nat_mul,show (k:ℝ)*((i:ℝ)/Q) = i*((k:ℝ)/Q) by ring]
  simp only [hw]
  rw [geom_sum_eq (wave_ne_one h hk),← wave_nat_mul,mul_div_cancel₀ _ hq.ne',
    wave_int,sub_self,zero_div]

lemma complete_grid (h : B < Q) (t : ℝ) :
    ∑ i ∈ range Q, phi B (t + (i:ℝ)/Q) = Q * coeff B 0 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [phi_expansion,mul_add,wave_add,← mul_assoc]
  rw [sum_comm,sum_eq_single_of_mem 0 (zero_mem B)]
  · simp [mul_comm]
  · intro k hk hk0
    have hq := (mem_bounds hk).trans_lt (show (B:ℝ) < Q by exact_mod_cast h)
    rw [← mul_sum,wave_grid hq hk0,mul_zero]

lemma norm_lower (h : B < Q) : 1 ≤ Q * coeff B 0 := by
  rw [← complete_grid h 0]
  have hs := single_le_sum (f:=fun i : ℕ => phi B (0 + (i:ℝ)/Q))
    (fun j _ => phi_nonneg ..) (mem_range.mpr (show 0 < Q by omega))
  simpa only [Nat.cast_zero,zero_div,zero_add,phi_zero] using hs

end Trig

end
end TwoPrimeWindows.Returns
