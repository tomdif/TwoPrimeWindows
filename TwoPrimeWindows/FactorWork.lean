module
public import TwoPrimeWindows.FactorChop
public import TwoPrimeWindows.FactorRecords
public import TwoPrimeWindows.ReturnTrace

/-!
# Deletions uniform over the intermediate points

Small variation is tested at the beginning of a multiplication
step. Energy and the records in the other operation are measured at
the end. One extra position per run pays for the discrepancy.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor

variable {b d r n a N Y : ℕ} {x : ℕ → Fin d → ℝ} {p : Budget}
    {I W : Finset ℕ} {K : Kernel d} {k : Frequency d}

def test (K : Kernel d) (x : ℕ → Fin d → ℝ) (b : ℕ) : Criterion d where
  samples := nextPoint x
  spectrum := weak K x b
  reserve := reserve K x b
  upper := reserve_le K x b
  mono := fun h => reserve_mono h x b
  loss := 1

lemma test_cap (K : Kernel d) (x : ℕ → Fin d → ℝ) (b : ℕ)
    (h : p.R ≤ p.T*p.H) : p.cap (test K x b) ≤ 2*p.bound d := by
  have hc : p.R * p.runs d ≤ p.cost d p.R p.T (2*p.D+1) (p.singles d) := by
    have h₁ := Nat.mul_le_mul_right (p.runs d) h
    have h₂ : p.T*p.H*p.runs d ≤
        p.T*(2*p.H*p.runs d+(p.H+1)*p.U) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (by omega)).trans
        (Nat.le_add_right ..))
    unfold Budget.cost
    omega
  simp only [Budget.cap,Budget.expense,Budget.bound,test,one_mul]
  omega

lemma sparse_move (o : Orbit x b) (hs : K.Supported p.B)
    (h : p.Valid d (limit b)) (s : Sparse x p.B p.H p.m p.R p.T p.ε I n a)
    (hk : k ∈ K.modes) (he : (weak K x b).energy (trim p.H I) k ≤ p.E)
    (hw : ∃ j ∈ I, 2*((p.R:ℝ)*p.ε) < circleDist (dot k (x j))) :
    p.SparseMove x (test K x b) I n a := by
  let C := trim p.H I
  have hm : C.card ≤ (chop C).card + (ends I).card :=
    (chop_size C).trans (Nat.add_le_add_left (ends_trim ..) _)
  have hend : (ends (chop C)).card ≤ (ends I).card :=
    (ends_chop C).trans (ends_trim ..)
  have hy := split_limit h.sparse
  by_cases h₁ : ∃ j ∈ I, p.ε ≤ circleDist (dot k (x j)) ∧
      (p.m:ℝ)*circleDist (dot k (x j)) < 1/2
  · obtain ⟨j,hj,hmin,hu⟩ := h₁
    obtain ⟨J,hJ,hc,hh,ht,h'⟩ := s.moderate_on h.sparse o (K.models hs x)
      h.length hk (shift_loss he) hy (chop_subset C) hend hm hw hj hmin hu
    refine ⟨J,hJ,hc,.inl ⟨hh,?_,h'⟩⟩
    simpa only [test,one_mul] using ht
  push Not at h₁
  have hb : (1:ℝ) ≤ b := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 2) ((o.lo 0).trans (o.hi 0)))
  have hcheap : p.E*scale b ≤ p.U :=
    (le_mul_of_one_le_left (mul_nonneg (le_trans (by norm_num) h.threshold)
      (scale_pos b).le) (one_le_pow₀ hb)).trans hy
  obtain ⟨J,hJ,hc,hh,ht,h'⟩ := s.persistent_on h.sparse o (K.models hs x)
    hk (shift_loss he) hcheap (limit_le b) (chop_subset C) hm hw h₁
  refine ⟨J,hJ,hc,.inr ⟨hh,?_,h'⟩⟩
  simpa only [test,one_mul] using ht

lemma peak (h : p.Valid d (limit b)) (o : Orbit x b) (hi : I ⊆ range N)
    (he : (range N \ I).card + p.D ≤ 2*p.bound d)
    (hr : 2*b*(1+2*p.bound d) ≤ p.v) (hv : 1/8 < (b:ℝ)*variation x I k) :
    ∃ j ∈ I, 2*((p.R:ℝ)*p.ε) < circleDist (dot k (x j)) := by
  let c := 2*((p.R:ℝ)*p.ε)
  have hc : 0 ≤ c := by have := h.sparse.tau; unfold c; positivity
  have hu : (p.v:ℝ)*c ≤ 1/8 := h.sparse.total
  have hb : (b:ℝ)*c ≤ 1/8 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast
      (show b ≤ p.v from (Nat.le_mul_of_pos_left b (by decide : 0 < 2)).trans
        ((Nat.le_mul_of_pos_right _ (by omega)).trans hr))) hc).trans hu
  have hh : 2*b*(ends I).card ≤ p.v := by
    have := (ends_remove hi).trans (Nat.add_le_add_right (ends_range _) _)
    exact (Nat.mul_le_mul_left _ (by omega)).trans hr
  have hh' : 2*(b:ℝ)*(ends I).card*c ≤ 1/8 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hh) hc).trans hu
  by_contra! ht
  have step (j : ℕ) (hj : j ∈ I) :
      2*circleDist (dot k (x j)) ≤ circleDist (dot k (x (j+1))) + 0 := by
    rw [mul_comm,add_zero]
    have hm := (mul_le_mul_of_nonneg_left (ht j hj) (Nat.cast_nonneg b)).trans hb
    exact o.small_step (by linarith only [hm])
  have hs := variation_ends (g:=fun _ => 0) (fun _ => le_rfl) step
  rw [sum_const_zero,add_zero] at hs
  have hl := variation_const (I:=ends I) (fun j hj => ht j (mem_ends.mp hj).1)
  have h' := hs.trans (mul_le_mul_of_nonneg_left hl (by norm_num))
  unfold c at hh'
  linarith only [mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg b),hv,hh']

theorem work (h : p.Valid d (limit b)) (o : Orbit x b) (hs : K.Supported p.B)
    (hl : K.Localized p.D r)
    (hc : Captured (K.spectrum (nextPoint x)) (nextPoint x) b Y (range N) W)
    (hw : W.card + d*(2*p.B+1) ≤ p.v)
    (hy : 8*(p.a*scale b)*d+2*p.bound d ≤ (Y:ℝ))
    (ht : p.R ≤ p.T*p.H)
    (hv : 2*b*(1+2*p.bound d) ≤ p.v) :
    p.Work x (test K x b) N W := by
  have hcap := test_cap K x b ht
  refine ⟨Nat.le_of_add_right_le hw,reserve_min hl x b,?_,?_⟩
  · intro I n a hi hd s ha
    by_cases hh : ∀ k ∈ K.modes, (weak K x b).energy (trim p.H I) k ≤ p.E →
        (b:ℝ)*variation x I k ≤ 1/8
    · refine .inl ⟨trim_sub ..,h.threshold,?_,?_,ha⟩
      · change _ < reserve K x b I / 5
        linarith only [reserve_min hl x b I,show 0 < (1/2:ℝ)^p.D by positivity]
      · change (∑ k ∈ (weak K x b).low (trim p.H I) p.E, K.weight k) ≤ reserve K x b I
        apply sum_le_sum_of_subset_of_nonneg _ (fun k hk _ => K.nonneg k (mem_filter.mp hk).1)
        intro k hk
        obtain ⟨hm,hlow⟩ := (weak K x b).mem_low.mp hk
        exact mem_filter.mpr ⟨hm,hh k hm hlow⟩
    push Not at hh
    obtain ⟨k,hk,he,hvar⟩ := hh
    exact .inr (sparse_move o hs h s hk he (peak h o hi (hd.trans hcap) hv hvar))
  intro I t q hi hd hr hu hq hh
  have hy' : 8*(p.a*scale b)*d+(range N \ I).card ≤ (Y:ℝ) := by
    apply le_trans _ hy
    gcongr
    exact_mod_cast (Nat.le_of_add_right_le (hd.trans hcap))
  exact hits hc (nextOrbit o) (K.models hs _) hw hi hy' h.precision h.record
    (by linarith only [h.threshold]) (centered K (nextPoint x) b) hr.pos hu hq hh

end Factor

end
end TwoPrimeWindows.Returns
