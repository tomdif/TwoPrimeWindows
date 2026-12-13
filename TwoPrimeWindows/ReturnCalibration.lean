module
public import TwoPrimeWindows.ReturnScale

/-!
# Checking the scale against all numerical hypotheses

The letters and record estimates need only exp(1) at least two.
Clear denominators in the remaining real inequalities and compare
integer powers of the common scale.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset Real
noncomputable section

namespace Scale
variable {s d b D B : ℕ}

lemma real_X (hs : 12 ≤ s) : (4096:ℝ) ≤ X s := by exact_mod_cast X_min hs

lemma real_X_pos (s : ℕ) : 0 < (X s:ℝ) := by exact_mod_cast X_pos s

lemma absorb {n m : ℕ} {z c : ℝ} (hs : 12 ≤ s) (hc : c ≤ 4096)
    (hc' : 0 ≤ c) (hz : z ≤ (X s:ℝ)^n) (hn : n+1 ≤ m) :
    c*z ≤ (X s:ℝ)^m := by
  have h := real_X hs
  calc
    _ ≤ (X s:ℝ) * (X s:ℝ)^n := (mul_le_mul_of_nonneg_left hz hc').trans
      (mul_le_mul_of_nonneg_right (hc.trans h) (by positivity))
    _ = (X s:ℝ)^(n+1) := (pow_succ' ..).symm
    _ ≤ _ := pow_le_pow_right₀ (by linarith) hn

lemma half_pow (n s : ℕ) : (1/2:ℝ)^(n*s) = 1/(X s:ℝ)^n := by
  rw [div_pow,one_pow]
  have he : (2:ℝ)^(n*s) = (X s:ℝ)^n := by exact_mod_cast pow_X n s
  rw [he]

lemma Fits.v_real (p : Fits s d b D B) : (length s:ℝ) ≤ (X s:ℝ)^16 := by
  exact_mod_cast (length_lt p.large).le

lemma Fits.r_real (p : Fits s d b D B) : (↑(16*s*d:ℕ):ℝ) ≤ (X s:ℝ)^6 := by
  exact_mod_cast p.mult

lemma Fits.tau (p : Fits s d b D B) :
    (length s:ℝ)*(2*(↑(16*s*d:ℕ)*(1/(X s:ℝ)^32))) ≤ 1/8 := by
  have hx := real_X_pos s
  have hz : (length s:ℝ) * ↑(16*s*d:ℕ) ≤ (X s:ℝ)^22 := by
    rw [show 22=16+6 by decide,pow_add]
    exact mul_le_mul p.v_real p.r_real (by positivity) (by positivity)
  have hl := absorb (m:=32) p.large (by norm_num : (16:ℝ) ≤ 4096) (by norm_num) hz (by decide)
  field_simp
  linarith only [hl]

lemma Fits.small (p : Fits s d b D B) :
    (X s:ℝ)*(b*(1/(X s:ℝ)^32)) < 1/2 := by
  have hx := real_X_pos s
  have hb : (b:ℝ) ≤ (X s:ℝ)^4 := by exact_mod_cast p.base_le
  have hl := absorb (m:=31) p.large (by norm_num : (3:ℝ) ≤ 4096) (by norm_num) hb (by decide)
  field_simp
  linarith only [hl,pow_pos hx 31]

lemma Fits.decay (p : Fits s d b D B) :
    2*(↑(16*s*d:ℕ)*(X s:ℝ)*(1/2:ℝ)^(128*s)) ≤ 1/(X s:ℝ)^32 := by
  have hx := real_X_pos s
  have hl := absorb (m:=95) p.large (by norm_num : (2:ℝ) ≤ 4096)
    (by norm_num) p.r_real (by decide)
  rw [half_pow]
  field_simp
  linarith only [hl]

lemma Fits.sparse (p : Fits s d b D B) :
    SparseBounds d B b (length s) (128*s) (X s) (16*s*d) (16*d) (256*b^2*s)
      (1/(X s:ℝ)^32) (256*(s:ℝ)) := by
  have hd : 0 < d := p.dim
  have hb := p.base
  have hs := p.large
  have hp : 0 < s := by omega
  refine ⟨X_pos _,by positivity,by positivity,by positivity,p.tau,p.small,p.decay,
    ?_,?_,p.bcap,p.scap⟩
  · push_cast
    exact le_of_eq (by ring)
  · have h₁ : 1 ≤ (b:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hb)
    push_cast
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) h₁) (by positivity)

lemma Fits.precision (p : Fits s d b D B) :
    Precision d B (128*s) (length s) (1/(X s:ℝ)^64) := by
  have hx := real_X_pos s
  have hs : 0 < s := lt_of_lt_of_le (by decide) p.large
  have hv : 0 < length s := by
    have := X_pos s
    unfold length
    positivity
  have hz : (length s:ℝ) * length s ≤ (X s:ℝ)^32 := by
    rw [show 32=16+16 by decide,pow_add]
    exact mul_le_mul p.v_real p.v_real (by positivity) (by positivity)
  have hy : (B:ℝ)*d*(length s:ℝ) ≤ (X s:ℝ)^24 := by
    rw [show 24=4+4+16 by decide,pow_add,pow_add]
    apply mul_le_mul _ p.v_real (by positivity) (by positivity)
    exact mul_le_mul (by exact_mod_cast p.width_le) (by exact_mod_cast p.dim_le)
      (by positivity) (by positivity)
  have h₁ := absorb (m:=128) p.large (by norm_num : (400:ℝ) ≤ 4096)
    (by norm_num) hz (by decide)
  have h₂ := absorb (m:=64) p.large (by norm_num : (400:ℝ) ≤ 4096)
    (by norm_num) hy (by decide)
  refine ⟨hv,?_⟩
  rw [half_pow]
  have h₃ : 2*(length s:ℝ)*(1/(X s:ℝ)^128) ≤ 1/(200*length s:ℝ) := by
    field_simp
    linarith only [h₁]
  have h₄ : 2*(B:ℝ)*d*(1/(X s:ℝ)^64) ≤ 1/(200*length s:ℝ) := by
    field_simp
    linarith only [h₂]
  exact (add_le_add h₃ h₄).trans_eq (by ring)

lemma exp_bound (s : ℕ) : (X s:ℝ)^32 ≤ exp (32*(s:ℝ)) := by
  have h : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
  have h' : (X s:ℝ)^32 = (2:ℝ)^(32*s) := by exact_mod_cast (pow_X 32 s).symm
  rw [h',show 32*(s:ℝ) = (↑(32*s:ℕ):ℝ)*1 by push_cast; ring,exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) h _

lemma Fits.record (p : Fits s d b D B) :
    RecordBounds (length s) b (256*b^2*s) (256*(s:ℝ)) (32*(s:ℝ)) := by
  have hb : 0 < b := p.base
  have hp : (12:ℝ) ≤ s := by exact_mod_cast p.large
  have hs : 0 < s := lt_of_lt_of_le (by decide) p.large
  refine ⟨by positivity,by linarith only [hp],by positivity,?_,?_,?_⟩
  · push_cast
    exact le_of_eq (by ring)
  · have hy : 2*(b:ℝ)+1 ≤ (X s:ℝ)^5 := by
      have h₀ : (1:ℝ) ≤ b := by exact_mod_cast hb
      exact (show 2*(b:ℝ)+1 ≤ 3*b by linarith only [h₀]).trans
        (absorb (n:=4) p.large (by norm_num) (by norm_num)
          (by exact_mod_cast p.base_le) (by decide))
    have hz : (length s:ℝ)*(2*b+1) ≤ (X s:ℝ)^21 := by
      rw [show 21=16+5 by decide,pow_add]
      exact mul_le_mul p.v_real hy (by positivity) (by positivity)
    have hh := (absorb (m:=32) p.large (by norm_num : (2:ℝ) ≤ 4096)
      (by norm_num) hz (by decide)).trans (exp_bound s)
    rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith only [hh]
  · have hz : (↑(256*b^2*s:ℕ):ℝ) ≤ (X s:ℝ)^6 := by exact_mod_cast p.letters
    have hh := (absorb (m:=32) p.large (by norm_num : (24:ℝ) ≤ 4096)
      (by norm_num) hz (by decide)).trans (exp_bound s)
    rw [show -(256*(s:ℝ))/8 = -(32*(s:ℝ)) by ring,
      exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith only [hh]

theorem Fits.valid (p : Fits s d b D B) : (budget s d b D B).Valid d b := by
  refine ⟨?_,p.deg,Nat.mul_pos (by decide : 0 < 128)
      (lt_of_lt_of_le (by decide : 0 < 12) p.large),
    p.sparse,p.record,p.precision,?_,?_⟩
  · have hp : (12:ℝ) ≤ s := by exact_mod_cast p.large
    change 30 ≤ 256*(s:ℝ)
    linarith only [hp]
  · change 1 ≤ (↑(2^(64*s):ℕ):ℝ)*(1/(X s:ℝ)^64)
    have := real_X_pos s
    rw [pow_X,Nat.cast_pow,mul_one_div,div_self (by positivity)]
  · change length s + 1 ≤ 2^(16*s)
    rw [pow_X]
    exact length_lt p.large

end Scale

end
end TwoPrimeWindows.Returns
