module
public import TwoPrimeWindows.WindowProduct
public import TwoPrimeWindows.WindowDifference

/-!
# The cycle criterion for translated periodic windows

Constancy on the two adjacent phases per window is equivalent to
constancy under every translation. Either is equivalent to acyclicity
of the graph defined by the period gcds and the window lengths.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Windows

open Finset
open scoped Classical

variable {ι : Type*} {S T : Finset ι} {q d : ι → ℕ} {P : ℕ} {i j : ι}

theorem Flat.binary (hf : Flat S q d P) : Binary S q d P :=
  fun a b _ _ => hf a b

theorem Binary.no_pair (hb : Binary S q d P) (h : Valid S q d P)
    (hi : i ∈ S) (hj : j ∈ S) (he : Edge q d i j) : ¬ Edge q d j i := by
  intro hf
  have hp := pair_positive h hi hj he hf
  exact hp.ne' (hb.vanish h (T:={i,j}) (two_subset hi hj)
    ⟨i,mem_insert_self ..⟩ _ (fun _ => le_rfl))

theorem Binary.acyclic (hb : Binary S q d P) (h : Valid S q d P) : Acyclic S q d := by
  intro T ht hn
  by_contra hs
  have he (i : ι) (hi : i ∈ T) : ∃ j ∈ T, Edge q d i j ∧ ¬ Edge q d j i := by
    by_contra hw
    exact hs ⟨i,hi,fun j hj he => hw ⟨j,hj,he,hb.no_pair h (ht hi) (ht hj) he⟩⟩
  exact (directed_positive h ht he).ne' (hb.vanish h ht hn _ (fun _ => le_rfl))

/-- Deciding the graph only involves pairwise gcds and divisibility. -/
theorem flat_iff_acyclic (h : Valid S q d P) : Flat S q d P ↔ Acyclic S q d :=
  ⟨fun hf => hf.binary.acyclic h,fun ha => ha.flat h⟩

/-- One-step phase tests suffice. -/
theorem binary_iff_flat (h : Valid S q d P) : Binary S q d P ↔ Flat S q d P :=
  ⟨fun hb => (hb.acyclic h).flat h,Flat.binary⟩

/-- Invariance passes to all subfamilies. -/
theorem Flat.sub (hf : Flat S q d P) (h : Valid S q d P) (ht : T ⊆ S) :
    Flat T q d P :=
  ((hf.binary.acyclic h).sub ht).flat (h.sub ht)

/-- There is only one possible common count. -/
theorem flat_iff_product (h : Valid S q d P) :
    Flat S q d P ↔ ∀ a, (∏ i ∈ S, (q i:ℤ))*hits S q d P a = P * ∏ i ∈ S, (d i:ℤ) := by
  refine ⟨fun hf => (hf.binary.acyclic h).product h,fun hp a b => ?_⟩
  have hq : 0 < ∏ i ∈ S, (q i:ℤ) :=
    prod_pos fun i hi => Int.natCast_pos.mpr (h.period hi)
  exact mul_left_cancel₀ hq.ne' ((hp a).trans (hp b).symm)

end LocalTransfer.Dyadic.Profile.Windows
