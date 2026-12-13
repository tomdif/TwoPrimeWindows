module
public import TwoPrimeWindows.ReturnKernel
public import TwoPrimeWindows.ReturnMean

/-!
# Two bounds for an unknown intermediate point

At each position suppose the multiplier is split in two. We have a
lower energy estimate from the end of the step and an upper variation
estimate from its beginning. Both are independent of the splitting.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor

/-- Multipliers used in the numerical bounds. -/
def limit (b : ℕ) := b*(2*b+1)

def scale (b : ℕ) : ℝ := (2*(b:ℝ)+1)^2

lemma scale_le (b : ℕ) : 1 ≤ scale b :=
  one_le_pow₀ (by linarith only [Nat.cast_nonneg (α:=ℝ) b])

lemma scale_pos (b : ℕ) : 0 < scale b := zero_lt_one.trans_le (scale_le b)

lemma limit_le (b : ℕ) : b ≤ limit b := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

lemma limit_sq (b : ℕ) : (limit b:ℝ)^2 = (b:ℝ)^2 * scale b := by
  simp only [limit,scale,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,mul_pow]

/-- The phase inequalities suffice. In particular y can be the point
at any integral factor of the step, chosen independently each time. -/
structure Between {d : ℕ} (x y : ℕ → Fin d → ℝ) (b : ℕ) : Prop where
  left : ∀ (k : Frequency d) j, circleDist (dot k (y j)) ≤ b*circleDist (dot k (x j))
  right : ∀ (k : Frequency d) j,
    circleDist (dot k (x (j+1))) ≤ b*circleDist (dot k (y j))

def nextPoint {d : ℕ} (x : ℕ → Fin d → ℝ) (j : ℕ) := x (j+1)

variable {d b r B D : ℕ} {x y : ℕ → Fin d → ℝ}
    {k : Frequency d} {I A U : Finset ℕ} {K : Kernel d}

def nextOrbit (o : Orbit x b) : Orbit (nextPoint x) b where
  scale := fun j => o.scale (j+1)
  lo := fun j => o.lo (j+1)
  hi := fun j => o.hi (j+1)
  step := fun j => o.step (j+1)

/-- Lower the signal by a fixed factor, preserving the frequency weights. -/
def dilute (S : Spectrum (Frequency d)) (b : ℕ) : Spectrum (Frequency d) :=
  { S with
    signal := fun k j => S.signal k j / scale b
    range := fun k j => ⟨div_nonneg (S.range k j).1 (scale_pos b).le,
      (div_le_one (scale_pos b)).mpr ((S.range k j).2.trans (scale_le b))⟩ }

lemma energy (S : Spectrum (Frequency d)) (b : ℕ) (I : Finset ℕ) (k : Frequency d) :
    (dilute S b).energy I k = S.energy I k / scale b := by
  simp only [Spectrum.energy,dilute,sum_div]

lemma misses (S : Spectrum (Frequency d)) (b : ℕ) (I A : Finset ℕ) (E : ℝ) :
    (dilute S b).misses I A E = S.misses I A (E*scale b) := by
  ext k
  simp only [Spectrum.mem_misses,Spectrum.mem_high,energy,lt_div_iff₀ (scale_pos b),
    ← mul_div_assoc,div_le_div_iff_of_pos_right (scale_pos b)]
  rfl

lemma positive (b : ℕ) (z : Fin d → ℝ) :
    PositiveSum (fun k => ((1-sinSq (dot k z)/scale b/2:ℝ):ℂ)) := by
  have hs := scale_pos b
  have h : 0 ≤ 1-1/scale b :=
    sub_nonneg.mpr ((div_le_one hs).mpr (scale_le b))
  have he := PositiveSum.add (PositiveSum.scale _ h (PositiveSum.one (d:=d)))
    (PositiveSum.scale (1/scale b) (by positivity) (PositiveSum.factor z))
  convert he using 1
  funext k
  push_cast
  ring

lemma centered (K : Kernel d) (x : ℕ → Fin d → ℝ) (b : ℕ) :
    (dilute (K.spectrum x) b).Centered := by
  intro U t l
  have hh : PositiveSum (fun k => (((dilute (K.spectrum x) b).damping U k ^ t : ℝ):ℂ)) := by
    simp only [Spectrum.damping,Kernel.spectrum,dilute,Complex.ofReal_pow,Complex.ofReal_prod]
    exact PositiveSum.pow (PositiveSum.prod U _ (fun j => positive b (x j))) t
  have h := hh.shift K l
  simp only [← Complex.ofReal_mul,← Complex.ofReal_sum,Complex.ofReal_re] at h
  exact h

def weak (K : Kernel d) (x : ℕ → Fin d → ℝ) (b : ℕ) :=
  dilute (K.spectrum (nextPoint x)) b

def good (K : Kernel d) (x : ℕ → Fin d → ℝ) (b : ℕ) (I : Finset ℕ) :=
  K.modes.filter fun k => (b:ℝ)*variation x I k ≤ 1/8

def reserve (K : Kernel d) (x : ℕ → Fin d → ℝ) (b : ℕ) (I : Finset ℕ) :=
  ∑ k ∈ good K x b I, K.weight k

lemma reserve_le (K : Kernel d) (x : ℕ → Fin d → ℝ) (b : ℕ) (I : Finset ℕ) :
    reserve K x b I ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun k hk _ => K.nonneg k hk)).trans (K.spectrum x).total

lemma reserve_mono (h : A ⊆ I) (x : ℕ → Fin d → ℝ) (b : ℕ) :
    reserve K x b I ≤ reserve K x b A := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun k hk _ => K.nonneg k (mem_filter.mp hk).1)
  intro k hk
  obtain ⟨hm,hh⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨hm,(mul_le_mul_of_nonneg_left (variation_mono h x k)
    (Nat.cast_nonneg b)).trans hh⟩

lemma reserve_min (hl : K.Localized D r) (x : ℕ → Fin d → ℝ) (b : ℕ) (I : Finset ℕ) :
    64 * (1/2:ℝ)^D ≤ reserve K x b I := by
  have hz : circleDist 0 = 0 := by
    rw [circleDist,lift_unique 0 (by norm_num) (by norm_num)]
    norm_num
  have h0 : 0 ∈ good K x b I := mem_filter.mpr ⟨hl.mem,by simp [variation,hz]⟩
  exact hl.center.trans (single_le_sum (f:=K.weight)
    (fun k hk => K.nonneg k (mem_filter.mp hk).1) h0)

lemma Between.reserve_bound (h : Between x y b) (hj : A ⊆ I) :
    reserve K x b I ≤ K.reserve y A := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun k hk _ => K.nonneg k (mem_filter.mp hk).1)
  intro k hk
  obtain ⟨hm,hh⟩ := mem_filter.mp hk
  refine mem_filter.mpr ⟨hm,(variation_mono hj y k).trans (le_trans ?_ hh)⟩
  unfold variation
  rw [mul_sum]
  exact sum_le_sum fun j _ => h.left k j

lemma Between.signal (h : Between x y b) (K : Kernel d) (k : Frequency d) (j : ℕ) :
    (weak K x b).signal k j ≤ (K.spectrum y).signal k j := by
  change sinSq (dot k (x (j+1))) / scale b ≤ sinSq (dot k (y j))
  apply (div_le_iff₀ (scale_pos b)).mpr
  apply (sinSq_bounds _).2.trans
  have ht := pow_le_pow_left₀ (circleDist_nonneg _) (h.right k j) 2
  have hs : 4*(b:ℝ)^2 ≤ scale b := by
    unfold scale
    nlinarith only [Nat.cast_nonneg (α:=ℝ) b]
  apply le_trans _ (mul_le_mul (sinSq_bounds _).1 hs (by positivity) (sinSq_nonneg _))
  linarith only [ht]

lemma Between.energy_bound (h : Between x y b) (K : Kernel d) (I : Finset ℕ)
    (k : Frequency d) : (weak K x b).energy I k ≤ (K.spectrum y).energy I k :=
  sum_le_sum fun j _ => h.signal K k j

lemma Between.score_bound (h : Between x y b) (K : Kernel d) (I : Finset ℕ) :
    (K.spectrum y).score I 1 ≤ (weak K x b).score I 1 := by
  change (∑ k ∈ K.modes, (K.spectrum y).mass I 1 k) ≤
    ∑ k ∈ K.modes, (weak K x b).mass I 1 k
  refine sum_le_sum fun k hk => ?_
  simp only [Spectrum.mass,pow_one]
  apply mul_le_mul_of_nonneg_left _ (K.nonneg k hk)
  apply prod_le_prod₀ (fun _ _ => ((K.spectrum y).factor ..).1.le)
  intro j _
  linarith only [h.signal K k j]

end Factor

end
end TwoPrimeWindows.Returns
