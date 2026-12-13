module
public import TwoPrimeWindows.ReturnShift
public import TwoPrimeWindows.ReturnRetain

/-!
# Simultaneous control of every admissible shift

One choice of positions suffices for all targets on those positions
and all bounded perturbations from the exterior. The shift condition is
tested against integer frequencies and includes integer combinations
of the exterior points with coefficients of absolute value at most b.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

variable {d r b D N H L B v : ℕ} {x : ℕ → Fin d → ℝ}
    {I J U W A P : Finset ℕ} {K : Kernel d} {δ : ℝ}

/-- J supplies the free choices. U contains the prescribed positions. -/
def Controls (x : ℕ → Fin d → ℝ) (b r D : ℕ) (J U : Finset ℕ) : Prop :=
  ∀ z : Fin d → ℝ, (∀ k, circleDist (dot k z) ≤ b*variation x U k) →
    ∀ C ⊆ J, 2^J.card < 2^D * (matchesAt x r J (z-pointSum x C)).card

/-- A finite list of frequencies suffices. Only the ones of small
variation on the exterior impose any conditions on the shift. -/
def Certificate (x : ℕ → Fin d → ℝ) (M : Finset (Frequency d)) (b r D : ℕ)
    (J U : Finset ℕ) : Prop :=
  ∀ z : Fin d → ℝ, (∀ k ∈ M, variation x U k ≤ 1/8 →
      circleDist (dot k z) ≤ b*variation x U k) →
    ∀ C ⊆ J, 2^J.card < 2^D * (matchesAt x r J (z-pointSum x C)).card

lemma Certificate.controls {M : Finset (Frequency d)}
    (h : Certificate x M b r D J U) : Controls x b r D J U :=
  fun _ hz => h _ (fun k _ _ => hz k)

theorem Kernel.control (hs : K.Supported B) (hl : K.Localized D r)
    (hd : 1 ≤ D) (hb : 1 ≤ b) (hj : J ⊆ I)
    (hscore : (K.spectrum x).score I 1 < 6*K.reserve x I/5)
    (small : ∀ k ∈ K.modes, (K.spectrum x).energy J k < 2*(D:ℝ) →
      (b:ℝ)*variation x (I \ J) k ≤ 1/1000) :
    Certificate x K.modes b r D J (I \ J) := by
  have hm := K.models hs x
  have he (k : Frequency d) (hk : k ∈ K.modes)
      (hh : (K.spectrum x).energy J k < 2*(D:ℝ)) :
      (K.spectrum x).energy (I \ J) k ≤ 1/32 := by
    have ht : 0 ≤ variation x (I \ J) k := sum_nonneg fun _ _ => circleDist_nonneg _
    have hu := le_mul_of_one_le_left ht (by exact_mod_cast hb : (1:ℝ) ≤ b)
    linarith only [hu,small k hk hh,hm.variation_energy (I \ J) k]
  have hsum := (K.spectrum x).retain_score hj he
  intro z hz C hc
  apply K.shifted_many (I:=I) hl
  · linarith only [hsum,hscore,K.reserve_min hl x I,show 0 < (1/2:ℝ)^D by positivity]
  intro k hk A ha
  obtain ⟨hk,hv⟩ := mem_filter.mp hk
  have hh : (K.spectrum x).energy J k < 2*(D:ℝ) := by
    have hu := (K.spectrum x).energy_mono hj k
    linarith only [hu,hm.variation_energy I k,hv,show (1:ℝ) ≤ D by exact_mod_cast hd]
  rw [show z - pointSum x C + pointSum x A = z + (pointSum x A - pointSum x C) by abel,
    dot_add_right]
  exact (circleDist_add ..).trans (add_le_add
    ((hz k hk ((variation_mono sdiff_subset x k).trans hv)).trans (small k hk hh))
    ((phase_difference (ha.trans hj) (hc.trans hj)).trans hv))

/-- One more layer than the number of large carries allowed at
energy below 2D. -/
def layerCount (b D : ℕ) := 2*b^2*D+1

theorem Adequate.control (ha : Adequate (Approx x δ) H (layerCount b D) A (trim H I))
    (o : Orbit x b) (hs : K.Supported B) (hl : K.Localized D r)
    (hd : 1 ≤ D) (p : Precision d B H v δ) (hb : b ≤ v) (hsize : A.card ≤ v)
    (ht : 20*b*(ends (I \ retain H I A)).card ≤ v)
    (hscore : (K.spectrum x).score I 1 < 6*K.reserve x I/5) :
    Certificate x K.modes b r D (retain H I A) (I \ retain H I A) := by
  have hb' : 1 ≤ b := le_trans (by decide : 1 ≤ 2) ((o.lo 0).trans (o.hi 0))
  refine Kernel.control hs hl hd hb' (retain_sub ..) hscore ?_
  intro k hk he
  have hh : (b:ℝ)^2 * (K.spectrum x).energy (retain H I A) k < layerCount b D := by
    unfold layerCount
    push_cast
    linarith only [mul_le_mul_of_nonneg_left he.le (sq_nonneg (b:ℝ))]
  exact o.small_variation p.pos hb ht
    (ha.omitted o (K.models hs x) p hsize (Nat.succ_pos _) hk hh)

namespace Budget
variable {p : Budget}

def correctionCost (p : Budget) (d b : ℕ) :=
  p.bound d + (2*p.H+1)*(d*p.u*layerCount b p.D)

/-- The deleted positions can be copied from the target. The new
layers cover all the shifts that the remaining positions can induce. -/
theorem certify (h : p.Valid d b) (c : p.Coverage x K N W) (o : Orbit x b)
    (hs : K.Supported p.B) (hl : K.Localized p.D r)
    (hz : 20*b*(1+p.correctionCost d b) ≤ p.v) :
    ∃ P ⊆ range N, P.card ≤ p.correctionCost d b ∧
      ∃ J ⊆ P, Certificate x K.modes b r p.D J (range N \ P) := by
  obtain ⟨I,hi,ht,hscore⟩ := stable h c o hs hl
  let C := trim p.H I
  have hn : Nested {C} := by
    intro A ha T hy
    rw [mem_singleton.mp ha,mem_singleton.mp hy]
    exact .inl subset_rfl
  obtain ⟨A,ha,hh,hA⟩ := (torusRule x C h.boxes).layers hn
    (by simp) p.H (layerCount b p.D)
  let J := retain p.H I A
  let P := range N \ I ∪ J
  have hj : J ⊆ I := retain_sub ..
  have hp : P ⊆ range N := union_subset sdiff_subset (hj.trans hi)
  have hd : P.card ≤ p.correctionCost d b :=
    (retain_cost hi p.H A).trans
      (Nat.add_le_add (Nat.le_of_add_right_le ht) (Nat.mul_le_mul_left _ hh))
  have heq : range N \ P = I \ J := by
    ext j
    simp only [P,mem_sdiff,mem_union]
    exact ⟨fun h => ⟨by_contra (fun h' => h.2 (.inl ⟨h.1,h'⟩)),fun h' => h.2 (.inr h')⟩,
      fun h => ⟨hi h.1,fun he => he.elim (fun h' => h'.2 h.1) h.2⟩⟩
  refine ⟨P,hp,hd,J,subset_union_right,?_⟩
  rw [heq]
  have he : (ends (I \ J)).card ≤ 1+p.correctionCost d b := by
    rw [← heq]
    apply (ends_remove (show range N \ P ⊆ range N from sdiff_subset)).trans
    rw [Finset.sdiff_sdiff_eq_self hp]
    exact Nat.add_le_add (ends_range _) hd
  have hb : 0 < b := lt_of_lt_of_le (by decide : 0 < 2) ((o.lo 0).trans (o.hi 0))
  have hbv : b ≤ p.v := (Nat.le_mul_of_pos_left b (by decide : 0 < 20)).trans
    ((Nat.le_mul_of_pos_right _ (by omega)).trans hz)
  have hu : A.card ≤ p.correctionCost d b :=
    (hh.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans (Nat.le_add_left ..)
  have hv : A.card ≤ p.v := by
    have hh' := (Nat.le_mul_of_pos_left (1+p.correctionCost d b)
      (by positivity : 0 < 20*b)).trans hz
    omega
  exact (hA C (mem_singleton_self _)).control o hs hl h.degree h.precision hbv hv
    ((Nat.mul_le_mul_left _ he).trans hz) hscore

theorem select (h : p.Valid d b) (c : p.Coverage x K N W) (o : Orbit x b)
    (hs : K.Supported p.B) (hl : K.Localized p.D r)
    (hz : 20*b*(1+p.correctionCost d b) ≤ p.v) :
    ∃ P ⊆ range N, P.card ≤ p.correctionCost d b ∧
      ∃ J ⊆ P, Controls x b r p.D J (range N \ P) := by
  obtain ⟨P,hp,ht,J,hj,hh⟩ := certify h c o hs hl hz
  exact ⟨P,hp,ht,J,hj,hh.controls⟩

end Budget

end
end TwoPrimeWindows.Returns
