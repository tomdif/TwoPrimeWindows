module
public import TwoPrimeWindows.ReturnBudget
public import TwoPrimeWindows.ReturnLocalized

/-!
# A deletion budget independent of orbit length

Bound the universe of candidate positions by a polynomial in the
dimension. This allows the same counting argument for every N.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Budget

/-- The local parameters Y, Z and τ specify the cutoff in energy,
the reciprocal separation scale and the phase bound off the chosen set. -/
structure Capacity (p : Budget) (d b Y Z : ℕ) (τ : ℝ) : Prop where
  pos : 0 < Z
  base : b ≤ p.v
  runs : 2*(1+p.bound d) ≤ p.v
  energy : 8*p.a*d+p.bound d ≤ (Y:ℝ)
  alphabet : p.R*(Z^2*Y) + d*(2*p.B+1) ≤ p.v
  phase : 2*((p.R:ℝ)*(1/Z)) ≤ τ
  small : 2*(b:ℝ)*τ < 1
  tail : 16*τ*(1+(b:ℝ)^2*Y) ≤ 1/256

variable {p : Budget} {d b Y Z N : ℕ} {τ : ℝ} {K : Kernel d}
    {x : ℕ → Fin d → ℝ} {I : Finset ℕ} {k : Frequency d}

theorem Capacity.peak (a : p.Capacity d b Y Z τ) (h : p.Valid d b)
    (o : Orbit x b) (hi : I ⊆ range N) (he : (range N \ I).card+p.D ≤ p.bound d)
    (hv : 1/8 < variation x I k) :
    ∃ j ∈ I, 2*((p.R:ℝ)*p.ε) < circleDist (dot k (x j)) := by
  let c := 2*((p.R:ℝ)*p.ε)
  have hc : 0 ≤ c := by have := h.sparse.tau; unfold c; positivity
  have hu : (p.v:ℝ)*c ≤ 1/8 := h.sparse.total
  apply o.peak_ends _ _ hv
  · have hb : (b:ℝ)*c ≤ 1/8 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast a.base) hc).trans hu
    unfold c at hb
    linarith only [hb]
  · have hh : 2*(ends I).card ≤ p.v := by
      have := (ends_remove hi).trans (Nat.add_le_add_right (ends_range _) _)
      have := a.runs
      omega
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hh) hc).trans hu

/-- W can be chosen once and retained through all later deletions
and truncations to shorter prefixes. -/
theorem Capacity.cover_all (a : p.Capacity d b Y Z τ) (h : p.Valid d b) (o : Orbit x b)
    (hs : K.Supported p.B) (N : ℕ) :
    ∃ W, ∀ n ≤ N, p.Coverage x K n W := by
  obtain ⟨W,hw,hc⟩ := o.capture_all (K.models hs x) h.sparse.binary a.pos
    h.sparse.bcap a.phase a.small a.tail N
  have hu := (Nat.add_le_add_right hw _).trans a.alphabet
  refine ⟨W,fun n hn => ⟨Nat.le_of_add_right_le hu,a.peak h o,?_⟩⟩
  intro I t q hi he hr ht hq hh
  have hy : 8*p.a*d+(range n \ I).card ≤ (Y:ℝ) :=
    le_trans (by gcongr; exact Nat.le_of_add_right_le he) a.energy
  exact (hc n hn).hits o (K.models hs x) hu hi hy h.precision h.record
    (by linarith only [h.threshold]) (K.centered x) hr.pos ht hq hh

theorem Capacity.cover (a : p.Capacity d b Y Z τ) (h : p.Valid d b) (o : Orbit x b)
    (hs : K.Supported p.B) (N : ℕ) :
    ∃ W, p.Coverage x K N W := by
  obtain ⟨W,hc⟩ := a.cover_all h o hs N
  exact ⟨W,hc N le_rfl⟩

end Budget

end
end TwoPrimeWindows.Returns
