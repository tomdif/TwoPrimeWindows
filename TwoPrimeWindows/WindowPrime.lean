module
public import TwoPrimeWindows.WindowGraph
public import Mathlib.Data.Finset.Max

/-!
# Reduced fractions and the pair test

If the reduced width denominators share one prime, invariance of
all pairs already implies joint invariance. For arbitrary widths,
the product of those denominators divides every common period of a
pairwise invariant family.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Windows

open Finset
open scoped Classical

variable {ι : Type*} {S T : Finset ι} {q d : ι → ℕ} {P : ℕ} {i j : ι}

/-- Reduced denominator of the fraction of time spent in a window. -/
def denom (q d : ι → ℕ) (i : ι) : ℕ := q i / Nat.gcd (q i) (d i)

def support (S : Finset ι) (q d : ι → ℕ) : Finset ℕ :=
  S.biUnion fun i => (denom q d i).primeFactors

def NoPair (S : Finset ι) (q d : ι → ℕ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, Edge q d i j → ¬ Edge q d j i

def PairwiseFlat (S : Finset ι) (q d : ι → ℕ) (P : ℕ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Flat {i,j} q d P

lemma NoPair.sub (ha : NoPair S q d) (ht : T ⊆ S) : NoPair T q d :=
  fun _ hi _ hj => ha _ (ht hi) _ (ht hj)

theorem PairwiseFlat.no_pair (ha : PairwiseFlat S q d P) (h : Valid S q d P) :
    NoPair S q d := by
  intro i hi j hj he
  exact (ha i hi j hj he.1).binary.no_pair (h.sub (two_subset hi hj))
    (mem_insert_self ..) (mem_insert_of_mem (mem_singleton_self _)) he

lemma Valid.denom_pos (h : Valid S q d P) (hi : i ∈ S) : 0 < denom q d i :=
  Nat.div_pos (Nat.le_of_dvd (h.period hi) (Nat.gcd_dvd_left ..))
    (Nat.gcd_pos_of_pos_left _ (h.period hi))

lemma Valid.exponent (h : Valid S q d P) (hi : i ∈ S) (p : ℕ) :
    (denom q d i).factorization p = (q i).factorization p - (d i).factorization p := by
  rw [denom,Nat.factorization_div (Nat.gcd_dvd_left ..),
    Nat.factorization_gcd (h.period hi).ne' (h.size i hi).ne',
    Finsupp.tsub_apply,Finsupp.inf_apply]
  omega

theorem Valid.prime (h : Valid S q d P) (hi : i ∈ S) {p : ℕ} (hp : p.Prime) :
    p ∣ denom q d i ↔ (d i).factorization p < (q i).factorization p := by
  have he := Nat.factorization_eq_zero_iff (denom q d i) p
  rw [h.exponent hi] at he
  simp only [hp,(h.denom_pos hi).ne',not_true_eq_false,or_false,false_or,
    Nat.sub_eq_zero_iff_le] at he
  exact (not_not.symm.trans (not_congr he.symm)).trans not_le

lemma Valid.le_of_no_edge (h : Valid S q d P) (hi : i ∈ S) (hj : j ∈ S)
    (hne : i ≠ j) (hn : ¬ Edge q d i j) (p : ℕ)
    (hp : (d i).factorization p < (q i).factorization p) :
    (q j).factorization p ≤ (d i).factorization p := by
  have hg : Nat.gcd (q i) (q j) ∣ d i := of_not_not fun h' => hn ⟨hne,h'⟩
  rw [← Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_left _ (h.period hi)).ne'
    (h.size i hi).ne',Nat.factorization_gcd (h.period hi).ne' (h.period hj).ne'] at hg
  have hm : min ((q i).factorization p) ((q j).factorization p) ≤
      (d i).factorization p := hg p
  omega

/-- An edge has a prime witness that also divides its source denominator. -/
theorem Valid.witness (h : Valid S q d P) (hi : i ∈ S) (hj : j ∈ S)
    (he : Edge q d i j) :
    ∃ p : ℕ, p.Prime ∧ p ∣ denom q d i ∧ (d i).factorization p < (q j).factorization p := by
  by_contra hn
  apply he.2
  rw [← Nat.factorization_prime_le_iff_dvd
    (Nat.gcd_pos_of_pos_left _ (h.period hi)).ne' (h.size i hi).ne']
  intro p hp
  rw [Nat.factorization_gcd (h.period hi).ne' (h.period hj).ne',Finsupp.inf_apply]
  by_contra! hm
  exact hn ⟨p,hp,(h.prime hi hp).mpr (lt_min_iff.mp hm).1,(lt_min_iff.mp hm).2⟩

theorem NoPair.common (ha : NoPair S q d) (h : Valid S q d P) {p : ℕ} (hp : p.Prime)
    (hc : ∀ i ∈ S, p ∣ denom q d i) : Acyclic S q d := by
  intro T ht hn
  obtain ⟨i,hi,hm⟩ := T.exists_max_image (fun i => (q i).factorization p) hn
  refine ⟨i,hi,fun j hj he => ?_⟩
  have hu := (h.prime (ht hj) hp).mp (hc j (ht hj))
  have hv := h.le_of_no_edge (ht hj) (ht hi) he.1.symm
    (ha i (ht hi) j (ht hj) he) p hu
  exact (hu.trans_le (hm j hj)).not_ge hv

theorem pair_test (h : Valid S q d P) {p : ℕ} (hp : p.Prime)
    (hc : ∀ i ∈ S, p ∣ denom q d i) : Flat S q d P ↔ PairwiseFlat S q d P :=
  ⟨fun hf _ hi _ hj _ => hf.sub h (two_subset hi hj),
    fun ha => ((ha.no_pair h).common h hp hc).flat h⟩

private lemma bound (ha : NoPair S q d) (h : Valid S q d P) (p B : ℕ)
    (hb : ∀ i ∈ S, (d i).factorization p < (q i).factorization p → (q i).factorization p ≤ B) :
    (∑ i ∈ S, (denom q d i).factorization p) ≤ B := by
  induction S using Finset.strongInductionOn generalizing B with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hn
    · simp
    obtain ⟨i,hi,hm⟩ := S.exists_max_image (fun i => (q i).factorization p) hn
    rw [← add_sum_erase S _ hi,h.exponent hi]
    have hr := ih _ (erase_ssubset hi) (ha.sub (erase_subset ..)) (h.sub (erase_subset ..))
    by_cases hd : (d i).factorization p < (q i).factorization p
    · have hj (j : ι) (hj : j ∈ S.erase i) (hz : (d j).factorization p < (q j).factorization p) :
          (q j).factorization p ≤ (d i).factorization p := by
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        apply h.le_of_no_edge hi hj hne.symm _ p hd
        intro he
        have hg := ha i hi j hj he
        exact (hz.trans_le (hm j hj)).not_ge (h.le_of_no_edge hj hi hne hg p hz)
      have := hr _ hj
      have hbi := hb i hi hd
      omega
    · have := hr B (fun j hj => hb j (mem_of_mem_erase hj))
      omega

/-- The denominator intervals at a prime are pairwise disjoint. -/
theorem NoPair.period (ha : NoPair S q d) (h : Valid S q d P) :
    (∏ i ∈ S, denom q d i) ∣ P := by
  have hz : ∀ i ∈ S, denom q d i ≠ 0 := fun i hi => (h.denom_pos hi).ne'
  rw [← Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr hz) h.pos.ne',
    Nat.factorization_prod hz]
  intro p
  rw [Finsupp.finsetSum_apply]
  exact bound ha h p _ fun i hi _ =>
    (Nat.factorization_le_iff_dvd (h.period hi).ne' h.pos.ne').mpr (h.dvd i hi) p

theorem PairwiseFlat.period (ha : PairwiseFlat S q d P) (h : Valid S q d P) :
    (∏ i ∈ S, denom q d i) ∣ P :=
  (ha.no_pair h).period h

end LocalTransfer.Dyadic.Profile.Windows
