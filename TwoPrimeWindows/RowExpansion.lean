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
namespace LocalTransfer.Dyadic.Profile.RowExpansion

open Finset
open scoped Classical

variable {K : Type*} [Field K] {ι : Type*} {S T : Finset ι} {i : ι}
  {A B : Type*} [Add A] {D : Finset A} {U : Finset B}
  {F : ι → A → K} {C : ι → B → K} {G : ι → B → A → K}

/-- Joint correlation over a finite set of times. -/
def corr (S : Finset ι) (D : Finset A) (F : ι → A → K) (a : ι → A) : K :=
  ∑ t ∈ D, ∏ i ∈ S, F i (t + a i)

/-- Constancy under all independent shifts of the rows. -/
def Fixed (S : Finset ι) (D : Finset A) (F : ι → A → K) : Prop :=
  ∀ a b, corr S D F a = corr S D F b

lemma corr_congr {H : ι → A → K} (he : ∀ i ∈ S, F i = H i) (D : Finset A) (a : ι → A) :
    corr S D F a = corr S D H a := by
  exact sum_congr rfl fun t _ => prod_congr rfl fun i hi => by rw [he i hi]

lemma Fixed.congr {H : ι → A → K} (hf : Fixed S D F) (he : ∀ i ∈ S, F i = H i) :
    Fixed S D H := by
  intro a b
  rw [← corr_congr he,← corr_congr he,hf a b]

private lemma vary_one (hi : i ∈ S) (h : ¬Fixed S D F)
    (c : B → K) (g : B → A → K) (L : K) (hn : L ≠ 0)
    (he : ∀ t, L * F i t = ∑ k ∈ U, c k * g k t) :
    ∃ k ∈ U, c k ≠ 0 ∧ ¬Fixed S D (Function.update F i (g k)) := by
  have hh (a : ι → A) : L * corr S D F a =
      ∑ k ∈ U, c k * corr S D (Function.update F i (g k)) a := by
    simp only [corr,mul_sum]
    rw [sum_comm (s:=U) (t:=D) (f:=fun k t =>
      c k * ∏ j ∈ S, Function.update F i (g k) j (t+a j))]
    apply sum_congr rfl
    intro t _
    have hu (k : B) :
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
  · have hf : Fixed S D (Function.update F i (g k)) :=
      of_not_not fun hn' => hc ⟨k,hk,hz,hn'⟩
    rw [hf a b]

variable [Zero B]

private lemma vary_partial (h : ¬Fixed S D F) (ht : T ⊆ S)
    (he : ∀ i ∈ S, ∃ L : K, L ≠ 0 ∧ ∀ t,
      L * F i t = ∑ k ∈ U, C i k * G i k t) :
    ∃ k : ι → B, (∀ i ∈ T, k i ∈ U ∧ C i (k i) ≠ 0) ∧
      ¬ Fixed S D (fun i => if i ∈ T then G i (k i) else F i) := by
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
      · simpa only [Function.update_self] using And.intro hj hc
      · rw [Function.update_of_ne (show u ≠ i from fun e => hi (e ▸ hu))]
        exact hk u hu
    · intro u _
      by_cases hu : u = i
      · simp [hu]
      · simp [hu]

theorem vary (h : ¬Fixed S D F)
    (he : ∀ i ∈ S, ∃ L : K, L ≠ 0 ∧ ∀ t,
      L * F i t = ∑ k ∈ U, C i k * G i k t) :
    ∃ k : ι → B, (∀ i ∈ S, k i ∈ U ∧ C i (k i) ≠ 0) ∧
      ¬ Fixed S D (fun i => G i (k i)) := by
  obtain ⟨k,hk,hh⟩ := vary_partial h (Subset.refl _) he
  exact ⟨k,hk,fun hv => hh (hv.congr fun i hi => by simp only [hi,↓reduceIte])⟩

end LocalTransfer.Dyadic.Profile.RowExpansion
