module
public import TwoPrimeWindows.ReturnSelection
public import TwoPrimeWindows.ReturnSparse

/-!
# Counters for the two operations at regular inputs

Both counters can be restricted to an arbitrary subset of the
remaining positions. Thus a trim can be followed by any number of
other operations before the next doubling comparison.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

variable {d H D r l t q u w n b B v L : ℕ} {I J V : Finset ℕ}
    {E δ a : ℝ} {x : ℕ → Fin d → ℝ} {K : Kernel d}

/-- The score and its reference mass can come from different
observations. The latter can only increase under restriction. -/
structure Criterion (d : ℕ) where
  samples : ℕ → Fin d → ℝ
  spectrum : Spectrum (Frequency d)
  reserve : Finset ℕ → ℝ
  upper : ∀ I, reserve I ≤ 1
  mono : ∀ {I J}, J ⊆ I → reserve I ≤ reserve J
  /-- Extra positions per run that a sparse operation may discard. -/
  loss : ℕ

def Kernel.criterion (K : Kernel d) (x : ℕ → Fin d → ℝ) : Criterion d where
  samples := x
  spectrum := K.spectrum x
  reserve := K.reserve x
  upper := K.reserve_le x
  mono := fun h => K.reserve_mono h x
  loss := 0

variable {F : Criterion d}

structure TrimCount (F : Criterion d)
    (D : ℕ) (E : ℝ) (I : Finset ℕ) (l : ℕ) : Prop where
  limit : l ≤ 2*D+1
  future : ∀ J ⊆ I, ∀ q, F.spectrum.Level J (F.reserve J) E q →
    (2:ℝ)^l * (1/2:ℝ)^D ≤ F.reserve J * q

lemma TrimCount.start (hl : ∀ J, 64*(1/2:ℝ)^D ≤ F.reserve J) : TrimCount F D E I 0 := by
  refine ⟨by omega,?_⟩
  intro J _ q hq
  have h := hl J
  have hm : 0 ≤ (1/2:ℝ)^D := by positivity
  rw [pow_zero,one_mul]
  exact (show (1/2:ℝ)^D ≤ F.reserve J by linarith only [h,hm]).trans
    (le_mul_of_one_le_right (by linarith only [h,hm]) (by exact_mod_cast hq.pos))

lemma TrimCount.mono (h : TrimCount F D E I l) (hs : J ⊆ I) : TrimCount F D E J l :=
  ⟨h.limit,fun A ha => h.future A (ha.trans hs)⟩

lemma TrimCount.advance (h : TrimCount F D E I l)
    (hr : F.spectrum.Regular I (trim H I) D (F.reserve I) E)
    (ht : F.spectrum.Level I (F.reserve I) E t) (htD : t < D)
    (hq : F.spectrum.Level (trim H I) (F.reserve I) E q) (hh : 4*t ≤ q) :
    TrimCount F D E (trim H I) (l+1) := by
  have hu := h.future I subset_rfl t ht
  constructor
  · have hD : (2:ℝ)^l * (1/2:ℝ)^D ≤ (D:ℝ) := hu.trans
      ((mul_le_of_le_one_left (Nat.cast_nonneg _) (F.upper I)).trans
        (by exact_mod_cast htD.le))
    rw [div_pow,one_pow,mul_one_div,div_le_iff₀ (by positivity)] at hD
    have h₂ : D ≤ 2^D := (Nat.lt_two_pow_self).le
    have hh' : 2^l ≤ 2^(D+D) := by
      rw [pow_add]
      apply le_trans _ (Nat.mul_le_mul_right _ h₂)
      exact_mod_cast hD
    have : l ≤ D+D := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh'
    omega
  intro A ha e he
  rw [pow_succ',mul_assoc]
  exact (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)).trans
    (Spectrum.trim_doubles hr hq hh he ha
      (F.mono (ha.trans (trim_sub ..))))

def SingleCount (x : ℕ → Fin d → ℝ) (δ : ℝ) (V : Finset ℕ)
    (H u L : ℕ) (I : Finset ℕ) (n : ℕ) : Prop :=
  ∃ S W, History (Approx x δ) V H (d*u) L S W n ∧
    (∀ T ∈ S, trim H I ∩ V ⊆ T) ∧ Disjoint I W

lemma SingleCount.start : SingleCount x δ V H u L I 0 :=
  ⟨∅,∅,.start,by simp,by simp⟩

lemma SingleCount.mono (h : SingleCount x δ V H u L I n) (hs : J ⊆ I) :
    SingleCount x δ V H u L J n := by
  obtain ⟨S,W,h,ht,hd⟩ := h
  exact ⟨S,W,h,fun T hT => (inter_subset_inter (trim_mono H hs) subset_rfl).trans (ht _ hT),hd.mono_left hs⟩

lemma SingleCount.limit (h : SingleCount x δ V H u L I n)
    (hu : 1 ≤ ((2^u : ℕ):ℝ)*δ) (hw : V.card+1 ≤ 2^w) :
    n < 2048*(w*(d*u*L)+(2*H+1)*(d*u*L)+1) := by
  obtain ⟨S,W,h,_⟩ := h
  exact torus_history_bound h hu hw

/-- The position chosen may lie outside V. Only the trimmed inputs
to the history are restricted to the universe of candidates. -/
theorem SingleCount.advance_of_hits (h : SingleCount x δ V H u L I n)
    (hh : Hits (band H) I (candidates (Approx x δ) V H (d*u) L {trim H I ∩ V})) :
    ∃ j ∈ I, SingleCount x δ V H u L (I.erase j) (n+1) := by
  obtain ⟨S,W,h,ht',hd⟩ := h
  obtain ⟨j,hj,ha⟩ := h.advance inter_subset_right ht' hd hh
  refine ⟨j,hj,insert (trim H I ∩ V) S,insert j W,ha,?_,?_⟩
  · intro T hT
    apply (inter_subset_inter (trim_mono H (erase_subset j I)) subset_rfl).trans
    rcases mem_insert.mp hT with rfl|hy
    · exact subset_rfl
    exact ht' T hy
  · rw [disjoint_left]
    intro l hl hw
    obtain ⟨hne,hli⟩ := mem_erase.mp hl
    exact (mem_insert.mp hw).elim hne (fun h => disjoint_left.mp hd hli h)

theorem SingleCount.advance (h : SingleCount x δ V H u L I n)
    (o : Orbit x b) (hs : K.Supported B) (hv : V.card ≤ v)
    (hi : I ⊆ V) (p : Precision d B H v δ) (c : RecordBounds v b L E a)
    (hr : (K.spectrum x).Regular I (trim H I) D (K.reserve x I) E)
    (ht : (K.spectrum x).Level I (K.reserve x I) E t)
    (hq : (K.spectrum x).Level (trim H I) (K.reserve x I) E q) (hh : q < 4*t) :
    ∃ j ∈ I, SingleCount x δ V H u L (I.erase j) (n+1) := by
  apply h.advance_of_hits
  rw [inter_eq_left.mpr ((trim_sub ..).trans hi)]
  exact orbit_hits o (K.models hs x) hv hi p c (K.centered x) hr.pos ht hq hh


end
end TwoPrimeWindows.Returns
