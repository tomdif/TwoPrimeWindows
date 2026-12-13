module
public import TwoPrimeWindows.FactorSpectrum
public import TwoPrimeWindows.ReturnSparse

/-!
# Removing the first position of each run

Energy at the next points sees all current phases except possibly the
first one in each run. Charge that one extra loss per run at a sparse
step. The sharper trimmed count still holds everywhere else.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor

variable {v b B d H m R T U n a : ℕ} {ε E : ℝ}
    {x : ℕ → Fin d → ℝ} {I J C : Finset ℕ} {K : Kernel d} {k : Frequency d}

def chop (I : Finset ℕ) := (trim 1 I).image (fun i => i+1)

lemma chop_subset (I : Finset ℕ) : chop I ⊆ I := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  exact mem_trim.mp hi 1 le_rfl

lemma chop_size (I : Finset ℕ) : I.card ≤ (chop I).card + (ends I).card := by
  have hi : Set.InjOn (fun i : ℕ => i+1) ↑(trim 1 I) :=
    fun _ _ _ _ h => Nat.add_right_cancel h
  simpa only [chop,card_image_of_injOn hi,one_mul] using trim_cost 1 I

lemma ends_chop (I : Finset ℕ) : (ends (chop I)).card ≤ (ends I).card := by
  have hs : ends (chop I) ⊆ ends I := by
    intro j hj
    obtain ⟨hh,hn⟩ := mem_ends.mp hj
    have h := chop_subset I hh
    refine mem_ends.mpr ⟨h,fun hh' => hn (mem_image.mpr ⟨j,mem_trim.mpr ?_,rfl⟩)⟩
    intro i hi
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
    · exact h
    exact hh'
  exact card_le_card hs

lemma chop_energy (C : Finset ℕ) (K : Kernel d) (x : ℕ → Fin d → ℝ) (k : Frequency d) :
    (K.spectrum x).energy (chop C) k ≤ (K.spectrum (nextPoint x)).energy C k := by
  have hi : Set.InjOn (fun i : ℕ => i+1) ↑(trim 1 C) :=
    fun _ _ _ _ h => Nat.add_right_cancel h
  apply le_trans _ ((K.spectrum (nextPoint x)).energy_mono (trim_sub 1 C) k)
  rw [Spectrum.energy,chop,sum_image hi]
  exact le_rfl

lemma shift_loss (he : (weak K x b).energy C k ≤ E) :
    (K.spectrum x).energy (chop C) k ≤ E * scale b := by
  rw [weak,energy,div_le_iff₀ (scale_pos b)] at he
  exact (chop_energy ..).trans he

lemma split_limit (s : SparseBounds d B (limit b) v H m R T U ε E) :
    (b:ℝ)^2*(E*scale b) ≤ U := by
  have := s.split
  rw [limit_sq] at this
  exact le_trans (le_of_eq (by ring)) this

end Factor

end
end TwoPrimeWindows.Returns
