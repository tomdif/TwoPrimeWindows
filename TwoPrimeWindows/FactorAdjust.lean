module
public import TwoPrimeWindows.FactorPeriod

/-!
# Adjusting a large step from either side

The two large losses at the end of each period can also be realized
with weights one and η, respectively. We use this freedom to tune the
total exterior weight to within one unit. A prescribed exterior can
supply the correction when the large steps alone would overshoot.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

namespace Cycle

variable (c : Cycle)

variable {n : ℕ} {P W : Finset ℕ}

/-- The largest weight at most one at each place in the period. -/
def small (i : ℕ) := c.earlyLoss i + c.lateGain i

lemma small_eq (i : ℕ) : c.small i = if i ≤ c.L then c.loss i else c.gain i := by
  unfold small earlyLoss lateGain
  split <;> simp

lemma small_ok : Admissible c.x c.z (fun j => c.small (c.index j)) := by
  intro j
  simp only [c.small_eq]
  split
  · exact c.loss_ok _
  exact c.gain_ok _

lemma small_nonneg (i : ℕ) : 0 ≤ c.small i :=
  add_nonneg (c.early_nonneg _) (c.late_nonneg _)

lemma small_le (i : ℕ) : c.small i ≤ 1 := by
  rw [c.small_eq]
  split
  next hi =>
    have he := c.early_le i
    simpa only [earlyLoss,tall,ite_eq_left hi,sub_zero] using he
  next hi =>
    rw [gain,ite_eq_right hi]
    split
    · exact le_rfl
    linarith only [c.eta_le]

lemma small_last : c.small (c.L+2) = c.η := by simp [small_eq,gain]

lemma small_sum : ∑ i ∈ range c.N, c.small i = c.D + (1+c.η) := by
  rw [show c.small = fun i => c.earlyLoss i + c.lateGain i from rfl,
    sum_add_distrib,c.sum_earlyLoss,c.sum_lateGain]

def large (n : ℕ) (P : Finset ℕ) := (range (n*c.N) \ P).filter (fun i => c.L < c.index i)

lemma large_sub (n : ℕ) (P : Finset ℕ) : c.large n P ⊆ range (n*c.N) \ P :=
  filter_subset _ _

lemma large_sum (hw : W ⊆ c.large n P) : ∑ i ∈ W, c.loss (c.index i) = (W.card:ℝ)*c.b := by
  have he : ∀ i ∈ W, c.loss (c.index i) = c.b := by
    intro i hi
    have hh := (mem_filter.mp (hw hi)).2
    rw [loss,ite_eq_right (by omega),ite_eq_right (by omega)]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]

def rest (n : ℕ) (P W : Finset ℕ) :=
  ∑ i ∈ (range (n*c.N) \ P) \ W, c.small (c.index i)

lemma rest_nonneg (n : ℕ) (P W : Finset ℕ) : 0 ≤ c.rest n P W :=
  sum_nonneg fun _ _ => c.small_nonneg _

lemma rest_add (n : ℕ) (P : Finset ℕ) :
    c.rest n P (c.large n P) + ((c.large n P).card:ℝ)*c.b = c.leave n P := by
  rw [← c.large_sum (n:=n) (P:=P) (W:=c.large n P) subset_rfl,rest,leave]
  refine Eq.trans ?_ (sum_sdiff (f:=fun i => c.loss (c.index i)) (c.large_sub n P))
  congr 1
  apply sum_congr rfl
  intro i hi
  have he := mem_sdiff.mp hi
  have hh : c.index i ≤ c.L :=
    le_of_not_gt fun ht => he.2 (mem_filter.mpr ⟨he.1,ht⟩)
  rw [c.small_eq,ite_eq_left hh]

lemma exclude (hc : Endpoints c.x (n*c.N) P) (hs : c.take n P ≤ c.K-1)
    (hw : W ⊆ c.large n P)
    (h₀ : c.K - (W.card:ℝ)*c.b ≤ c.rest n P W)
    (h₁ : (W.card:ℝ)*c.b - (c.K+1) ≤ c.rest n P W) : False := by
  let g := fun i => if i ∈ W then c.loss (c.index i) else c.small (c.index i)
  have hg : Admissible c.x c.z g := by
    intro i
    unfold g
    split
    · exact c.loss_ok _
    exact c.small_ok _
  have hf := c.gain_ok.forbid_signed hg c.zpos c.target (fun _ => c.gain_nonneg _) hc hs
  have ha := c.gain_ok.forbid hg c.zpos c.target (fun _ => c.gain_nonneg _) hc hs
  have hw' := hw.trans (c.large_sub n P)
  have he : ∑ i ∈ W, g i = (W.card:ℝ)*c.b := by
    rw [sum_congr rfl (g:=fun i => c.loss (c.index i)) (fun _ hi => ite_eq_left hi)]
    exact c.large_sum hw
  have ht (i) (hi : i ∈ (range (n*c.N) \ P) \ W) : g i = c.small (c.index i) :=
    ite_eq_right (mem_sdiff.mp hi).2
  have hm := sum_congr rfl ht
  have hu (i) (hi : i ∈ (range (n*c.N) \ P) \ W) : g i ≤ 1 :=
    (ht i hi).le.trans (c.small_le _)
  rw [rest,← hm] at h₀ h₁
  rcases lt_or_ge ((W.card:ℝ)*c.b) c.K with h|h
  · obtain ⟨D,hd,hl,hr⟩ := reach (sub_pos.mpr h) hu h₀
    have hh : Disjoint D W := disjoint_left.mpr fun _ hi => (mem_sdiff.mp (hd hi)).2
    have hh' := ha (D ∪ W) (union_subset (hd.trans sdiff_subset) hw')
    rw [sum_union hh,he] at hh'
    linarith only [hr,hh' (by linarith only [hl])]
  have h' := ha W hw' (by rwa [he])
  rw [he] at h'
  obtain ⟨D,hd,hl,hr⟩ := reach (sub_pos.mpr h') hu h₁
  have hh := hf W hw' D (hd.trans sdiff_subset)
  rw [he] at hh
  linarith only [hl,hh (by linarith only [hr])]

end Cycle

end Factor.Scalar

end
end TwoPrimeWindows.Returns
