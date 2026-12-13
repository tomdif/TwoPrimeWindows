module
public import TwoPrimeWindows.ReturnMean
public import TwoPrimeWindows.ReturnTail

/-!
# Tensor product of the finite positive kernels

A single bad coordinate suffices for the off-box estimate. The
constant coefficient is independent of the requested degree of decay.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Trig
variable {d D h B r : ℕ}

def tensor (d B r : ℕ) (hr : 1 ≤ r) : Kernel d where
  modes := Fintype.piFinset (fun _ => band B)
  weight := fun k => ∏ i, weight B (4*r*(B+1)) (B+1) (k i)
  nonneg := fun _ _ => prod_nonneg (fun _ _ =>
    weight_nonneg (grid_count hr B) (Nat.succ_pos B) _)
  value := fun y => ∏ i, average B (4*r*(B+1)) (B+1) (y i)
  bounds := by
    intro y
    have hp (i : Fin d) :=
      average_bounds (grid_count hr B) (Nat.succ_pos B) (grid_count hr B) (y i)
    exact ⟨prod_nonneg (fun i _ => (hp i).1),
      prod_le_one₀ (fun i _ => (hp i).1) (fun i _ => (hp i).2)⟩
  expansion := by
    intro y
    rw [Complex.ofReal_prod]
    simp only [expansion]
    rw [prod_univ_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [dot,wave_sum,Complex.ofReal_prod,prod_mul_distrib]

lemma tensor_supported (d B : ℕ) (hr : 1 ≤ r) : (tensor d B r hr).Supported B := by
  intro k hk i
  exact mem_bounds (Fintype.mem_piFinset.mp hk i)

lemma tensor_weight (d B : ℕ) (hr : 1 ≤ r) :
    (tensor d B r hr).weight 0 = (1/(4*r:ℝ))^d := by
  have hw := weight_zero (grid_count hr B) (Nat.succ_pos B)
  have hp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  simp only [tensor,Pi.zero_apply,hw,prod_const,card_univ,Fintype.card_fin]
  congr 1
  push_cast
  field_simp

lemma center_lower (hd : 1 ≤ d) (hr : 1 ≤ r) (hh : 4*r ≤ 2^h) :
    64*(1/2:ℝ)^((h+6)*d) ≤ (1/(4*r:ℝ))^d := by
  have hp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have he : (4:ℝ)*r ≤ 2^h := by exact_mod_cast hh
  have hl : (1/2:ℝ)^h ≤ 1/(4*r:ℝ) := by
    rw [div_pow,one_pow]
    exact one_div_le_one_div_of_le (by positivity) he
  have hn : (1/2:ℝ)^(6*d) ≤ (1/2:ℝ)^6 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [add_mul,pow_add,mul_comm ((1/2:ℝ)^(h*d)),← mul_assoc,pow_mul _ h d]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hl d)
  apply mul_le_of_le_one_left (by positivity)
  norm_num at hn
  linarith only [hn]

lemma tensor_tail (hr : 1 ≤ r) (hD : 1 ≤ D) (y : Fin d → ℝ)
    (hy : ∃ i, 1/(r:ℝ) ≤ circleDist (y i)) :
    (tensor d (width r D) r hr).value y ≤ (1/2:ℝ)^D := by
  obtain ⟨i,hi⟩ := hy
  let B := width r D
  let g := average B (4*r*(B+1)) (B+1)
  have hb (j : Fin d) : 0 ≤ g (y j) ∧ g (y j) ≤ 1 :=
    average_bounds (grid_count hr B) (Nat.succ_pos B) (grid_count hr B) _
  change ∏ j, g (y j) ≤ _
  rw [← mul_prod_erase _ (fun j => g (y j)) (mem_univ i)]
  apply le_trans (mul_le_of_le_one_right (hb i).1
    (prod_le_one₀ (fun j _ => (hb j).1) (fun j _ => (hb j).2)))
  exact (average_tail B hr hi).trans (decay hr hD)

theorem tensor_localized (hd : 1 ≤ d) (hr : 1 ≤ r) (hh : 4*r ≤ 2^h) :
    (tensor d (width r ((h+6)*d)) r hr).Localized ((h+6)*d) r where
  tail := tensor_tail hr (Nat.mul_pos (by omega) hd)
  mem := Fintype.mem_piFinset.mpr fun _ => zero_mem _
  center := (center_lower hd hr hh).trans_eq (tensor_weight d _ hr).symm

/-- A kernel meeting all of the Fourier requirements of Section 2. -/
theorem positive_kernel (hd : 1 ≤ d) (hr : 1 ≤ r) (hh : 4*r ≤ 2^h) :
    ∃ K : Kernel d, K.Localized ((h+6)*d) r ∧
      ∀ x : ℕ → Fin d → ℝ, Models (K.spectrum x) x (width r ((h+6)*d)) ∧
        (K.spectrum x).Centered :=
  ⟨_,tensor_localized hd hr hh,fun x =>
    ⟨Kernel.models _ (tensor_supported d _ hr) x,Kernel.centered _ x⟩⟩

end Trig

end
end TwoPrimeWindows.Returns
