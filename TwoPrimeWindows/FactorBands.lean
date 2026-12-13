module
public import TwoPrimeWindows.FactorListSharp

/-!
# Equal exact costs for different multiplier intervals

Adding allowed steps can only increase the optimal budgets. Near the
maximum the sum of the two costs grows too slowly to change on every
block of two increments. This gives coincidences of exact optima.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

namespace Price

open scoped Classical

variable {A B : Finset ℕ} {b m n i j : ℕ}

lemma fixed_mono (R : Rule) (hb : A ⊆ B) : F R A b ≤ F R B b := by
  apply Nat.find_min' (fixed_exists R A b)
  intro x o hx
  have he : Fixed R B b (F R B b) := Nat.find_spec (fixed_exists R B b)
  exact he x o (fun j => hb (hx j))

lemma prefix_mono (R : Rule) (hb : A ⊆ B) : H R A b ≤ H R B b := by
  apply Nat.find_min' (prefix_exists R A b)
  intro x o hx
  have he : Prefix R B b (H R B b) := Nat.find_spec (prefix_exists R B b)
  exact he x o (fun j => hb (hx j))

def flat (f : ℕ → ℕ) (n : ℕ) := (range n).filter fun i => f i = f (i+2)

lemma telescope (f : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ range n, f (i+2)) + f 1 + f 0 = (∑ i ∈ range n, f i) + f n + f (n+1) := by
  have he : (∑ i ∈ range n, f (i+2)) + f 1 = ∑ i ∈ range (n+1), f (i+1) :=
    (sum_range_succ' (fun i => f (i+1)) n).symm
  rw [he,← sum_range_succ' f,sum_range_succ f (n+1),sum_range_succ f n]

lemma flat_bound {f : ℕ → ℕ} (hf : Monotone f) (n : ℕ) :
    n + 2*f 0 ≤ (flat f n).card + 2*f (n+1) := by
  have he (i : ℕ) : 1+f i ≤ (if f i = f (i+2) then 1 else 0) + f (i+2) := by
    have := hf (by omega : i ≤ i+2)
    split <;> omega
  have hh := sum_le_sum (s:=range n) (fun i _ => he i)
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,sum_const,card_range,
    smul_eq_mul,smul_eq_mul,mul_one,mul_one] at hh
  have := telescope f n
  have h₀ := hf (by decide : 0 ≤ 1)
  have h₁ : f n ≤ f (n+1) := hf (Nat.le_succ n)
  unfold flat
  omega

def band (b i : ℕ) := Icc (b-i) b

lemma band_mono (b : ℕ) : Monotone (band b) := by
  intro i j he a ha
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp ha
  exact mem_Icc.mpr ⟨by omega,h₂⟩

lemma band_alphabet (hm : 5 ≤ b-i) : Alphabet (band b i) (b-i) (b-i) b := by
  have he : b-i ∈ band b i := mem_Icc.mpr ⟨le_rfl,by omega⟩
  have hl : 2 ≤ b-i := by omega
  refine ⟨hl,he,he,mem_Icc.mpr ⟨by omega,le_rfl⟩,fun _ ha => mem_Icc.mp ha,?_⟩
  exact fun a ha => rate_down hl hm (mem_Icc.mp ha).1

lemma band_fixed (hb : 10 ≤ b) (hn : 5*n ≤ b) :
    fixedCenter (b-n) b ≤ fixedCenter b b + 1 := by
  have he : b-n+n = b := by omega
  have hh : ((b-n:ℕ):ℝ)+n = b := by exact_mod_cast he
  have hv : 5*(n:ℝ) ≤ b := by exact_mod_cast hn
  have hu : (10:ℝ) ≤ b := by exact_mod_cast hb
  have ht : (0:ℝ) < ((b-n:ℕ):ℝ)-1 := by linarith only [hh,hv,hu]
  have hx : (ratio (b-n)-1)*b/3 ≤ 1 := by
    unfold ratio
    field_simp
    linarith only [hh,hv,hu]
  rw [fixedCenter]
  linarith only [hx,fixedCenter_floor (l:=b) (b:=b) (by omega)]

lemma diag_change {u v : ℝ} (hu : 0 < u) (hv : u ≤ v) (hh : 4*v ≤ 5*u) :
    ((u-2)/u^2 - (v-2)/v^2)*(v^2/3) ≤ 5*(v-u)/12 := by
  have hp := hu.trans_le hv
  have ht : (u-2)/u^2 - (v-2)/v^2 ≤ 1/u - 1/v := by
    field_simp
    linarith only [pow_le_pow_left₀ hu.le hv 2]
  apply (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ v^2/3)).trans
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hv)]

lemma band_prefix (hb : 10 ≤ b) (hn : 5*n ≤ b) :
    center b (b-n,b-n) - center b (b,b) ≤ 5*(n:ℝ)/12 := by
  rw [centers,diagonal_eq (by omega),diagonal_eq (by omega)]
  have hh : ((b-n:ℕ):ℝ)+n = b := by exact_mod_cast (show b-n+n = b by omega)
  have hv : 5*(n:ℝ) ≤ b := by exact_mod_cast hn
  have hu : (10:ℝ) ≤ b := by exact_mod_cast hb
  unfold diagonal
  apply le_trans (diag_change (by linarith only [hh,hv,hu])
    (by linarith only [hh,Nat.cast_nonneg (α:=ℝ) n]) (by linarith only [hh,hv]))
  linarith only [hh]

end Price

end Factor.Scalar

end
end TwoPrimeWindows.Returns
