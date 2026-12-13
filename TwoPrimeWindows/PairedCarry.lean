module
public import TwoPrimeWindows.PairedArcs

/-!
# The integral carry between the two words

The two remainders add to an integer multiple of s minus one, up to
a short signed perturbation. The lost part of the first remainder's
range is essential at base three.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Paired

open _root_.LocalTransfer.Dyadic.Profile.Tree

variable {s q u e v z w k r y : ℤ}

lemma smaller_scale (he : -q < u*e ∧ u*e < q) (hs : 0 ≤ s) (hu : s ≤ u) :
    -q < s*e ∧ s*e < q := by
  rcases le_or_gt 0 e with h|h
  · have := mul_le_mul_of_nonneg_right hu h
    have := mul_nonneg hs h
    omega
  have := mul_le_mul_of_nonpos_right hu h.le
  have := mul_nonpos_of_nonneg_of_nonpos hs h.le
  omega

lemma no_jump (hs : 3 ≤ s) (hq : 0 < q) (hy : 0 ≤ y)
    (h : 2*s*y+q < 2*s*q) (he : -q < 2*s*e ∧ 2*s*e < q)
    (hd : q ∣ y-e) : y=e := by
  obtain ⟨k,hk⟩ := hd
  have hp : 0 < 2*s := by omega
  have hh : -q < y-e ∧ y-e < q := by
    have hm := mul_le_mul_of_nonneg_right (show 1 ≤ 2*s by omega) hq.le
    have hp' := mul_nonneg hp.le hy
    constructor
    · apply lt_of_mul_lt_mul_left _ hp.le
      linarith only [hm,hp',he.2]
    · apply lt_of_mul_lt_mul_left _ hp.le
      linarith only [h,he.1]
  rcases lt_trichotomy k 0 with h|h|h
  · have := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) hq.le
    linarith only [hh.1,this,hk]
  · rw [h,mul_zero] at hk
    omega
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) hq.le
    linarith only [hh.2,this,hk]

lemma carry_zero (hs : 3 ≤ s) (hq : 0 < q)
    (hz : 0 ≤ z) (hz' : s*z+q < s*q) (hw : 0 ≤ w) (hw' : w ≤ q)
    (hv : -q < s*v ∧ s*v < q) (he : z+w=(s-1)*k*q+v) : k=0 := by
  have hp : 0 < s := by omega
  have hlarge := mul_le_mul_of_nonneg_right (show 2 ≤ s-1 by omega) hq.le
  have hh : -((s-1)*q) < z+w-v ∧ z+w-v < (s-1)*q := by
    constructor
    · have hv' := smaller_scale hv (by decide : (0:ℤ) ≤ 1) (show 1 ≤ s by omega)
      rw [one_mul] at hv'
      omega
    · apply lt_of_mul_lt_mul_left _ hp.le
      linarith only [mul_le_mul_of_nonneg_left hlarge hp.le,hz',hv.1,
        mul_le_mul_of_nonneg_left hw' hp.le]
  have hh' : 0 ≤ (s-1)*q := by omega
  rcases lt_trichotomy k 0 with h|h|h
  · linarith only [mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) hh',he,hh.1]
  · exact h
  · linarith only [mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) hh',he,hh.2]

theorem coupling (hs : 3 ≤ s) (hq : 0 < q) (hu : s ≤ u)
    (hz : 0 ≤ z) (hz' : s*z+q < s*q) (hw : 0 ≤ w) (hw' : w ≤ q)
    (he : -q < u*((s-1)*e) ∧ u*((s-1)*e) < q)
    (h₁ : u*z=r*q+e) (h₂ : z+w=(s-1)*(k+r)*q+(s-1)*e) :
    k=0 ∧ r=0 := by
  have hp : 0 ≤ s := by omega
  have hh := carry_zero hs hq hz hz' hw hw' (smaller_scale he hp hu) h₂
  rw [hh,mul_zero,zero_mul,zero_add] at h₂
  have hpos : 0 ≤ e := nonneg_of_mul_nonneg_right
    (show 0 ≤ (s-1)*e by omega) (by omega)
  have hv := (le_mul_of_one_le_left hpos (show 1 ≤ s-1 by omega)).trans
    (le_mul_of_one_le_left (show 0 ≤ (s-1)*e by omega) (show 1 ≤ u by omega))
  have hu' : 0 ≤ u := by omega
  have hz'' := mul_le_mul_of_nonneg_left (show z ≤ (s-1)*e by omega) hu'
  have := mul_nonneg hu' hz
  rcases lt_trichotomy r 0 with h|h|h
  · have := mul_le_mul_of_nonneg_right (show r ≤ -1 by omega) hq.le
    linarith
  · omega
  · have := mul_le_mul_of_nonneg_right (show 1 ≤ r by omega) hq.le
    linarith

end LocalTransfer.Dyadic.Profile.Paired
