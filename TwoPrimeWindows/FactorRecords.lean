module
public import TwoPrimeWindows.FactorSpectrum
public import TwoPrimeWindows.ReturnLocalized

/-!
# Carry records for the smaller signal

A carry now costs as little as one over the square of limit b.
Increasing the number of layers pays for exactly this change.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset Real
noncomputable section

namespace Factor

variable {d b B v H L Y t q K : ℕ} {δ E a M : ℝ} {x : ℕ → Fin d → ℝ}
    {I V W A : Finset ℕ} {S : Spectrum (Frequency d)}

theorem code (c : Captured S x b Y V W)
    (o : Orbit x b) (h : Models S x B) (hw : W.card + d*(2*B+1) ≤ v)
    (hi : I ⊆ V) (hy : 8*(a*scale b)*d+(V \ I).card ≤ (Y:ℝ))
    (p : Precision d B H v δ) (r : RecordBounds v (limit b) L E a) (he : 4 ≤ E)
    (ha : Adequate (Approx x δ) H L A (trim H I ∩ W)) :
    Nonempty ((dilute S b).Code I (trim H I) (band H A) E
      (records L (alphabet W d b B))) := by
  have hs := scale_pos b
  have hl : 8*(a*scale b)*(b:ℝ)^2 ≤ L := by
    apply le_trans _ r.length
    rw [limit_sq]
    exact le_of_eq (by ring)
  have hu : 4 ≤ E*scale b :=
    he.trans (le_mul_of_one_le_right (by linarith only [he]) (scale_le b))
  obtain ⟨F,hf,hp,hn⟩ := c.labels o h hw hi hy p r.positive
    (mul_nonneg r.nonneg hs.le) hl hu ha
  have hcost : ((alphabet W d b B).card:ℝ)*exp (-a) ≤ 1/2 := by
    apply le_trans _ r.letters
    apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
    have hh := (alphabet_bound (b:=b) hw).trans (Nat.mul_le_mul_left v
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (limit_le b)) _))
    exact_mod_cast hh
  refine Spectrum.code_of_records r.nonneg hcost r.total F ?_ ?_ ?_
  · rwa [misses]
  · rw [misses]
    intro k hk
    rw [energy,le_div_iff₀ hs]
    exact le_trans (le_of_eq (by ring)) (hp k hk)
  · rw [misses]
    intro k hk l hl' he'
    rw [energy,energy,energy,← mul_div_assoc,div_le_div_iff_of_pos_right hs,
      div_le_div_iff_of_pos_right hs]
    exact hn k hk l hl' he'

theorem hits (c : Captured S x b Y V W)
    (o : Orbit x b) (h : Models S x B) (hw : W.card + d*(2*B+1) ≤ v)
    (hi : I ⊆ V) (hy : 8*(a*scale b)*d+(V \ I).card ≤ (Y:ℝ))
    (p : Precision d B H v δ) (r : RecordBounds v (limit b) L E a) (he : 4 ≤ E)
    (hc : (dilute S b).Centered) (hm : 0 < M)
    (ht : (dilute S b).Level I M E t)
    (ht' : (dilute S b).Level (trim H I) M E q) (hq : q < 4*t) :
    Hits (band H) I (candidates (Approx x δ) W H K L {trim H I ∩ W}) := by
  apply Spectrum.hits_of_codes (A:=records L (alphabet W d b B))
    (band H) hm (by linarith only [he]) hc ht ht' hq
  intro A hA
  exact code c o h hw hi hy p r he ((mem_candidates.mp hA).2 _ (mem_singleton_self _))

end Factor

end
end TwoPrimeWindows.Returns
