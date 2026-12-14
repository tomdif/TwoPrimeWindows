module
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.Ring

/-!
# Detecting varying joint correlations by linearity

If each row is a linear combination of other rows and the joint
correlation varies with the shifts, then some choice of a single
nonzero term at each row also varies. No independence of the
expanding families is required.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Words

open Finset
open scoped Classical

variable {K : Type*} [Field K] {ι : Type*} {S T : Finset ι} {n : ℕ}
  {F : ι → ℕ → K} {C : ι → ℕ → K} {G : ι → ℕ → ℕ → K}
  {i : ι} {z : K}

/-- Joint correlation, with each input given as a function on natural
times. Periodicity is required only in the Fourier specialization. -/
def corr (S : Finset ι) (n : ℕ) (F : ι → ℕ → K) (a : ι → ℕ) : K :=
  ∑ t ∈ range n, ∏ i ∈ S, F i (t + a i)

/-- Constancy under all independent shifts of the rows. -/
def Fixed (S : Finset ι) (n : ℕ) (F : ι → ℕ → K) : Prop :=
  ∀ a b, corr S n F a = corr S n F b

lemma corr_congr {H : ι → ℕ → K} (he : ∀ i ∈ S, F i = H i) (n : ℕ) (a : ι → ℕ) :
    corr S n F a = corr S n H a := by
  exact sum_congr rfl fun t _ => prod_congr rfl fun i hi => by rw [he i hi]

lemma Fixed.congr {H : ι → ℕ → K} (hf : Fixed S n F) (he : ∀ i ∈ S, F i = H i) :
    Fixed S n H := by
  intro a b
  rw [← corr_congr he,← corr_congr he,hf a b]

private lemma vary_one (hi : i ∈ S) (h : ¬Fixed S n F)
    (c : ℕ → K) (g : ℕ → ℕ → K) (L : K) (hn : L ≠ 0)
    (he : ∀ t, L * F i t = ∑ k ∈ range n, c k * g k t) :
    ∃ k ∈ range n, c k ≠ 0 ∧ ¬Fixed S n (Function.update F i (g k)) := by
  have hh (a : ι → ℕ) : L * corr S n F a =
      ∑ k ∈ range n, c k * corr S n (Function.update F i (g k)) a := by
    simp only [corr,mul_sum]
    rw [sum_comm (s:=range n) (t:=range n) (f:=fun k t =>
      c k * ∏ j ∈ S, Function.update F i (g k) j (t+a j))]
    apply sum_congr rfl
    intro t _
    have hu (k : ℕ) :
        (∏ j ∈ S.erase i, Function.update F i (g k) j (t+a j)) =
          ∏ j ∈ S.erase i, F j (t+a j) :=
      prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
    rw [← mul_prod_erase S _ hi,← mul_assoc,he,sum_mul]
    apply sum_congr rfl
    intro k _
    rw [← mul_prod_erase S _ hi,hu,Function.update_self,mul_assoc]
  by_contra hc
  apply h
  intro a b
  apply mul_left_cancel₀ hn
  rw [hh,hh]
  apply sum_congr rfl
  intro k hk
  by_cases hz : c k = 0
  · simp [hz]
  · have hf : Fixed S n (Function.update F i (g k)) :=
      of_not_not fun hn' => hc ⟨k,hk,hz,hn'⟩
    rw [hf a b]

private lemma vary_partial (h : ¬Fixed S n F) (ht : T ⊆ S)
    (he : ∀ i ∈ S, ∃ L : K, L ≠ 0 ∧ ∀ t,
      L * F i t = ∑ k ∈ range n, C i k * G i k t) :
    ∃ k : ι → ℕ, (∀ i ∈ T, k i < n ∧ C i (k i) ≠ 0) ∧
      ¬ Fixed S n (fun i => if i ∈ T then G i (k i) else F i) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simpa⟩
  | @insert i T hi ih =>
    obtain ⟨k,hk,hv⟩ := ih ((subset_insert ..).trans ht)
    have hi' := ht (mem_insert_self ..)
    obtain ⟨L,hl,hr⟩ := he i hi'
    obtain ⟨j,hj,hc,hn⟩ := vary_one hi' hv (C i) (G i) L hl
      (by simpa only [hi,↓reduceIte] using hr)
    refine ⟨Function.update k i j,?_,fun ha => hn (ha.congr ?_)⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl|hu
      · simpa only [Function.update_self] using And.intro (mem_range.mp hj) hc
      · rw [Function.update_of_ne (show u ≠ i from fun e => hi (e ▸ hu))]
        exact hk u hu
    · intro u _
      by_cases hu : u = i
      · simp [hu]
      · simp [hu]

theorem vary (h : ¬Fixed S n F)
    (he : ∀ i ∈ S, ∃ L : K, L ≠ 0 ∧ ∀ t,
      L * F i t = ∑ k ∈ range n, C i k * G i k t) :
    ∃ k : ι → ℕ, (∀ i ∈ S, k i < n ∧ C i (k i) ≠ 0) ∧
      ¬ Fixed S n (fun i => G i (k i)) := by
  obtain ⟨k,hk,hh⟩ := vary_partial h (Subset.refl _) he
  exact ⟨k,hk,fun hv => hh (hv.congr fun i hi => by simp only [hi,↓reduceIte])⟩

end LocalTransfer.Dyadic.Profile.Words
