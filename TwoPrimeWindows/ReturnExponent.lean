module
public import TwoPrimeWindows.ReturnSpectrum
public import Mathlib.Data.Nat.Find

/-!
# Integer exponents in the simultaneous return argument

The largest exponent sustaining the required score yields a large
weight on modes of high energy. A fourfold increase after trimming
forces the product of the exponent and the reference mass to double
by the next such step.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns.Spectrum

open Finset
variable {κ : Type*} {S : Spectrum κ} {U V I C J : Finset ℕ}
  {D t q l : ℕ} {E M M' : ℝ}

structure Level (S : Spectrum κ) (U : Finset ℕ) (M E : ℝ) (t : ℕ) : Prop where
  pos : 0 < t
  meets : 6*M/5 ≤ S.score U t
  stops : ∀ q > t, S.score U q < 6*M/5
  abundant : M/5 ≤ ∑ k ∈ S.high U E, S.mass U t k

structure Regular (S : Spectrum κ) (I C : Finset ℕ) (D : ℕ) (M E : ℝ) : Prop where
  sub : C ⊆ I
  threshold : 30 ≤ E
  small : (1/2:ℝ)^D < M/5
  low_mass : ∑ k ∈ S.low C E, S.weight k ≤ M
  start : 6*M/5 ≤ S.score I 1

lemma Regular.pos (h : Regular S I C D M E) : 0 < M := by
  have hx : 0 < (1/2:ℝ)^D := by positivity
  linarith only [h.small,hx]

theorem Regular.exponent (h : Regular S I C D M E) (hu : C ⊆ U) (hi : U ⊆ I) :
    ∃ t < D, Level S U M E t := by
  have hl := (S.low_mono hu E).trans h.low_mass
  have hD : S.score U D < 6*M/5 := by
    linarith only [S.score_tail U D h.threshold, hl, h.small]
  have he : ∃ q : ℕ, S.score U q < 6*M/5 := ⟨D,hD⟩
  let q := Nat.find he
  have hq : S.score U q < 6*M/5 := Nat.find_spec he
  have hqD : q ≤ D := Nat.find_min' he hD
  have hpos : 1 < q := by
    by_contra! hh
    exact (not_le.mpr hq) (h.start.trans (S.score_compare hi hh))
  have ht : 6*M/5 ≤ S.score U (q-1) :=
    le_of_not_gt (Nat.find_min he (show q-1 < q by omega))
  refine ⟨q-1,by omega,by omega,ht,fun l hl' => ?_,?_⟩
  · exact (S.score_compare subset_rfl (show q ≤ l by omega)).trans_lt hq
  · have hs : (∑ k ∈ S.low U E, S.mass U (q-1) k) ≤ M := by
      apply le_trans _ hl
      exact sum_le_sum fun _ hk => S.mass_le _ _ (S.mem_low.mp hk).1
    rw [S.split_score U (q-1) E] at ht
    linarith only [hs,ht]

lemma Level.mono (h : Level S V M E t) (h' : Level S U M E q) (hu : U ⊆ V) : t ≤ q := by
  by_contra! hn
  exact (not_le.mpr (h'.stops t hn)) (h.meets.trans (S.score_compare hu le_rfl))

theorem Level.scale_back (h : Level S U M E t) (he : 30 ≤ E) (hg : q+l ≤ t) :
    (16:ℝ)^l * (M/5) ≤ S.score U q := by
  apply (mul_le_mul_of_nonneg_left h.abundant (by positivity : (0:ℝ) ≤ 16^l)).trans
  rw [mul_sum]
  have ht : S.high U E ⊆ S.modes := filter_subset _ _
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg ht
    (fun k hk _ => S.mass_nonneg U q hk))
  apply sum_le_sum
  intro k hk
  obtain ⟨hm,hh⟩ := S.mem_high.mp hk
  have hd : 16*S.damping U k ≤ 1 := by linarith only [S.damping_small (he.trans hh.le)]
  have hpos := S.damping_pos U k
  calc
    _ ≤ 16^l * S.mass U (q+l) k := mul_le_mul_of_nonneg_left
      (S.mass_compare subset_rfl hg hm) (by positivity)
    _ = S.mass U q k * (16*S.damping U k)^l := by unfold mass; rw [mul_pow,pow_add]; ring
    _ ≤ _ := mul_le_of_le_one_right (S.mass_nonneg _ _ hm)
      (pow_le_one₀ (by positivity) hd)

/-- Compare any two trim-only steps in order, irrespective of the
operations that occur between them. -/
theorem trim_doubles (h : Regular S I C D M E)
    (hC : Level S C M E l) (ht : 4*t ≤ l)
    (hJ : Level S J M' E q) (hj : J ⊆ C) (hm : M ≤ M') :
    2*(M*t) ≤ M'*q := by
  have hp := h.pos
  have hp' := hp.trans_le hm
  rcases le_or_gt (2*t) q with hq|hq
  · rw [show (2:ℝ)*(M*t) = M*((2*t:ℕ):ℝ) by push_cast; ring]
    exact mul_le_mul hm (by exact_mod_cast hq) (by positivity) hp'.le
  · have ht' := hC.scale_back (q:=q+1) (l:=2*t) h.threshold (by omega)
    have hw := (ht'.trans (S.score_compare hj le_rfl)).trans_lt (hJ.stops _ (by omega))
    have he : 12*(t:ℝ) ≤ 16^(2*t) := by
      have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ 15 by norm_num) (2*t)
      rw [show (1:ℝ)+15=16 by norm_num] at hb
      push_cast at hb
      linarith only [hb,Nat.cast_nonneg (α:=ℝ) t]
    have hx : 2*(M*t) ≤ M' := by
      linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ M/5 by positivity),hw]
    exact hx.trans (le_mul_of_one_le_right hp'.le (by exact_mod_cast hJ.pos))

end TwoPrimeWindows.Returns.Spectrum
