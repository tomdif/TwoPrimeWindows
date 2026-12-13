module
public import TwoPrimeWindows.FactorBands

/-!
# Three consecutive multiplier intervals with identical budgets

Each jump in the sum of the two optima can break at most two
consecutive triples. A linear lower bound counts stable triples
among intervals ending at the same maximum.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

namespace Price

variable (R S : Rule) {b n i : ℕ}

def total (b i : ℕ) := F R (band b i) b + H S (band b i) b

lemma total_mono (b : ℕ) : Monotone (total R S b) := by
  intro i j hi
  exact Nat.add_le_add (fixed_mono R (band_mono b hi)) (prefix_mono S (band_mono b hi))

lemma fixed_change (hb : 10 ≤ b) (hn : 5*n ≤ b) :
    F R (band b n) b ≤ F R (band b 0) b + 20 := by
  have ht := (fixed_window R (b:=b) (by omega) (band_alphabet (i:=n) (by omega))).2
  have hu := (fixed_window R (b:=b) (by omega) (band_alphabet (i:=0) (by omega))).1
  rw [Nat.sub_zero] at hu
  have hh : (F R (band b n) b:ℝ) < F R (band b 0) b + (21:ℝ) := by
    linarith only [band_fixed hb hn,ht,hu]
  have hi : F R (band b n) b < F R (band b 0) b + 21 := by exact_mod_cast hh
  omega

lemma total_change (hb : 10 ≤ b) (hn : 5*n ≤ b) :
    12*total R S b n ≤ 12*total R S b 0 + 5*n + 504 := by
  have h₀ : Fits b 11 (H S (band b 0) b) (b,b) :=
    prefix_eleven S (by omega) (band_alphabet (i:=0) (b:=b) (by omega))
  have h₁ : Fits b 11 (H S (band b n) b) (b-n,b-n) :=
    prefix_eleven S (by omega) (band_alphabet (i:=n) (b:=b) (by omega))
  have hf : (F R (band b n) b:ℝ) ≤ F R (band b 0) b + (20:ℝ) := by
    exact_mod_cast fixed_change R hb hn
  have he : 12*(total R S b n:ℝ) ≤ 12*(total R S b 0:ℝ) + 5*n + 504 := by
    simp only [total,Nat.cast_add]
    linarith only [hf,(abs_le.mp h₀).1,(abs_le.mp h₁).2,band_prefix hb hn]
  exact_mod_cast he

/-- The horizon n has n starting positions, ending at index n+1. -/
theorem flat_count (hb : 10 ≤ b) (hn : 5*(n+1) ≤ b) :
    n ≤ 6*(flat (total R S b) n).card + 509 := by
  have hh := flat_bound (total_mono R S b) n
  have ht := total_change R S hb hn
  omega

theorem many_equal (hb : 10 ≤ b) :
    b ≤ 30*(flat (total R S b) (b/5-1)).card + 2554 := by
  have h := flat_count R S hb (by omega : 5*(b/5-1+1) ≤ b)
  omega

lemma unchanged {A : Finset ℕ} (hi : i ∈ flat (total R S b) n)
    (hl : band b i ⊆ A) (hu : A ⊆ band b (i+2)) :
    F R A b = F R (band b i) b ∧ H S A b = H S (band b i) b := by
  have he := (mem_filter.mp hi).2
  unfold total at he
  have h₀ := fixed_mono (b:=b) R hl
  have h₁ := fixed_mono (b:=b) R hu
  have h₂ := prefix_mono (b:=b) S hl
  have h₃ := prefix_mono (b:=b) S hu
  omega

lemma different_rates (hb : 10 ≤ b) (hn : 5*(n+1) ≤ b)
    (hi : i < n) (j k : ℕ) (hj : i ≤ j) (hk : k ≤ i+2) (hjk : j < k) :
    rate (b-j) (b-j) < rate (b-k) (b-k) := by
  have he := diagonal_gap (i:=b-k) (j:=b-j) (T:=b-j)
    (by omega) (by omega) le_rfl
  have hh := (joint_pos (T:=b-j) (by omega)).trans_le he
  simp only [value] at hh
  linarith only [hh]

/-- Three different consecutive minimum multipliers with the same
exact pair of optimal costs. Even allowing either of the added
multipliers separately cannot change either optimum. -/
theorem exact_coincidence (hb : 2555 ≤ b) :
    ∃ i < 510, (∀ j, i ≤ j → j ≤ i+2 → Alphabet (band b j) (b-j) (b-j) b) ∧
      (∀ j k, i ≤ j → k ≤ i+2 → j < k → rate (b-j) (b-j) < rate (b-k) (b-k)) ∧
      ∀ A, band b i ⊆ A → A ⊆ band b (i+2) →
        F R A b = F R (band b i) b ∧ H S A b = H S (band b i) b := by
  have hn : 5*(510+1) ≤ b := by omega
  have h := flat_count R S (by omega : 10 ≤ b) hn
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (flat (total R S b) 510).card by omega)
  have hh := mem_range.mp (mem_filter.mp hi).1
  exact ⟨i,hh,fun j _ _ => band_alphabet (by omega),
    different_rates (by omega) hn hh,fun _ => unchanged R S hi⟩

end Price

end Factor.Scalar

end
end TwoPrimeWindows.Returns
