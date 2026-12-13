module
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# One selection for a nested family of inputs

An abstract extension rule suffices. A point that cannot be approximated
by the current selection extends a free set. A size bound on free sets
then limits every layer. This avoids any prediction of later inputs.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset

def Nested (S : Finset (Finset ℕ)) : Prop :=
  ∀ C ∈ S, ∀ D ∈ S, C ⊆ D ∨ D ⊆ C

structure ExtensionRule (P : Finset ℕ → ℕ → Prop) (V : Finset ℕ) (K : ℕ) where
  free : Finset ℕ → Prop
  empty : free ∅
  mono : ∀ {A B : Finset ℕ} {j : ℕ}, A ⊆ B → P A j → P B j
  extend : ∀ {A : Finset ℕ} {j : ℕ}, A ⊆ V → free A → j ∈ V → j ∉ A → ¬ P A j →
    free (insert j A)
  size : ∀ A ⊆ V, free A → A.card ≤ K

variable {P : Finset ℕ → ℕ → Prop} {V U A B C W : Finset ℕ}
  {S : Finset (Finset ℕ)} {H K L j : ℕ}

namespace ExtensionRule

variable (E : ExtensionRule P V K)

lemma complete (h : A ⊆ U) (hu : U ⊆ V) (hf : E.free A) :
    ∃ B, A ⊆ B ∧ B ⊆ U ∧ E.free B ∧ ∀ j ∈ U, j ∉ B → P B j := by
  classical
  let M := U.powerset.filter fun T => A ⊆ T ∧ E.free T
  have hm : A ∈ M := mem_filter.mpr ⟨mem_powerset.mpr h,subset_rfl,hf⟩
  obtain ⟨B,hb,hmax⟩ := M.exists_max_image card ⟨A,hm⟩
  obtain ⟨hbu,ha,hbf⟩ := mem_filter.mp hb
  have hbu' := mem_powerset.mp hbu
  refine ⟨B,ha,hbu',hbf,fun j hj hn => ?_⟩
  by_contra hp
  have hm' : insert j B ∈ M := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hj hbu'),ha.trans (subset_insert ..),
      E.extend (hbu'.trans hu) hbf (hu hj) hn hp⟩
  have he := hmax _ hm'
  rw [card_insert_of_notMem hn] at he
  omega

/-- The same set works when restricted to every member of the chain. -/
theorem simultaneous (hs : Nested S) (hu : U ⊆ V) :
    ∃ A, A ⊆ U ∧ E.free A ∧
      (∀ j ∈ A, ∃ C ∈ S, j ∈ C) ∧
      ∀ C ∈ S, ∀ j ∈ C, j ∈ U → j ∉ A → P (A ∩ C) j := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|hne
    · subst S
      exact ⟨∅,empty_subset _,E.empty,by simp,by simp⟩
    obtain ⟨D,hd,hmax⟩ := S.exists_max_image card hne
    have hsub (C : Finset ℕ) (hc : C ∈ S) : C ⊆ D := by
      rcases hs C hc D hd with h|h
      · exact h
      · exact (eq_of_subset_of_card_le h (hmax C hc)).symm.subset
    have hs' : Nested (S.erase D) := fun C hc T ht =>
      hs C (mem_of_mem_erase hc) T (mem_of_mem_erase ht)
    obtain ⟨A,ha,hf,hmem,hcover⟩ := ih _ (erase_ssubset hd) hs'
    have had : A ⊆ U ∩ D := by
      intro i hi
      obtain ⟨C,hc,hic⟩ := hmem i hi
      exact mem_inter.mpr ⟨ha hi,hsub C (mem_of_mem_erase hc) hic⟩
    obtain ⟨B,hab,hb,hbf,hfull⟩ := E.complete had (inter_subset_left.trans hu) hf
    refine ⟨B,hb.trans inter_subset_left,hbf,fun _ hi =>
      ⟨D,hd,(mem_inter.mp (hb hi)).2⟩,fun C hc i hi hiu hn => ?_⟩
    by_cases eq : C = D
    · subst C
      exact E.mono (subset_inter subset_rfl (hb.trans inter_subset_right))
        (hfull i (mem_inter.mpr ⟨hiu,hi⟩) hn)
    · exact E.mono (inter_subset_inter hab subset_rfl)
        (hcover C (mem_erase.mpr ⟨eq,hc⟩) i hi hiu (fun ha' => hn (hab ha')))

end ExtensionRule

/-- Positions within H of one of the selected positions. -/
def band (H : ℕ) (A : Finset ℕ) : Finset ℕ :=
  A.biUnion fun a => (range (2*H+1)).image fun i => a+i-H

lemma mem_band : j ∈ band H A ↔ ∃ a ∈ A, j ≤ a+H ∧ a ≤ j+H := by
  constructor
  · intro h
    obtain ⟨a,ha,he⟩ := mem_biUnion.mp h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    have hl := mem_range.mp hi
    exact ⟨a,ha,by omega⟩
  · rintro ⟨a,ha,h₁,h₂⟩
    exact mem_biUnion.mpr ⟨a,ha,mem_image.mpr
      ⟨j+H-a,mem_range.mpr (by omega),by omega⟩⟩

lemma mem_band_self (H : ℕ) (hj : j ∈ A) : j ∈ band H A :=
  mem_band.mpr ⟨j,hj,by omega⟩

lemma band_mono (H : ℕ) (h : A ⊆ B) : band H A ⊆ band H B := by
  intro j hj
  obtain ⟨a,ha,he⟩ := mem_band.mp hj
  exact mem_band.mpr ⟨a,h ha,he⟩

lemma band_size (H : ℕ) (A : Finset ℕ) : (band H A).card ≤ (2*H+1)*A.card := by
  rw [Nat.mul_comm _ A.card]
  apply card_biUnion_le_card_mul
  exact fun _ _ => card_image_le.trans (card_range _).le

def Adequate (P : Finset ℕ → ℕ → Prop) (H L : ℕ) (A C : Finset ℕ) : Prop :=
  ∃ f : ℕ → Finset ℕ,
    (∀ i < L, f i ⊆ A ∩ C) ∧
    (∀ i < L, ∀ l < i, ∀ a ∈ f i, ∀ b ∈ f l, a+H < b ∨ b+H < a) ∧
    ∀ j ∈ C, j ∉ band H A → ∀ i < L, P (f i) j

/-- One small set is adequate for every member of the nested history.
The separated layers give disjoint readout intervals between layers. -/
theorem ExtensionRule.layers (E : ExtensionRule P V K)
    (hs : Nested S) (hv : ∀ C ∈ S, C ⊆ V) (H L : ℕ) :
    ∃ A ⊆ V, A.card ≤ K*L ∧ ∀ C ∈ S, Adequate P H L A C := by
  induction L with
  | zero =>
    exact ⟨∅,empty_subset _,by simp,fun _ _ =>
      ⟨fun _ => ∅,by simp,by simp,by simp⟩⟩
  | succ n ih =>
    obtain ⟨A,ha,hsize,hold⟩ := ih
    obtain ⟨B,hb,hf,_,hnew⟩ := E.simultaneous hs
      (show V \ band H A ⊆ V from sdiff_subset)
    have hb' := hb.trans sdiff_subset
    have hcard : (A ∪ B).card ≤ K*(n+1) := by
      rw [Nat.mul_succ]
      exact (card_union_le ..).trans (Nat.add_le_add hsize (E.size B hb' hf))
    refine ⟨A ∪ B,union_subset ha hb',hcard,fun C hc => ?_⟩
    obtain ⟨f,hf₁,hf₂,hf₃⟩ := hold C hc
    let g := fun i : ℕ => if i=n then B ∩ C else f i
    refine ⟨g,?_,?_,?_⟩
    · intro i hi
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he|he
      · rw [show g i=B ∩ C by simp [g,he]]
        exact inter_subset_inter subset_union_right subset_rfl
      · rw [show g i=f i by simp [g,he.ne]]
        exact (hf₁ i he).trans (inter_subset_inter subset_union_left subset_rfl)
    · intro i hi l hl a hm b ht
      have hl' : l < n := by omega
      rw [show g l=f l by simp [g,hl'.ne]] at ht
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he|he
      · rw [show g i=B ∩ C by simp [g,he]] at hm
        have hn := (mem_sdiff.mp (hb (mem_inter.mp hm).1)).2
        have ha' := (mem_inter.mp (hf₁ l hl' ht)).1
        by_contra! h
        exact hn (mem_band.mpr ⟨b,ha',by omega⟩)
      · rw [show g i=f i by simp [g,he.ne]] at hm
        exact hf₂ i he l hl a hm b ht
    · intro j hj hn i hi
      have hna : j ∉ band H A := fun h => hn (band_mono _ subset_union_left h)
      have hnb : j ∉ B := fun h => hn (mem_band_self H (mem_union_right _ h))
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he|he
      · rw [show g i=B ∩ C by simp [g,he]]
        exact hnew C hc j hj (mem_sdiff.mpr ⟨hv C hc hj,hna⟩) hnb
      · rw [show g i=f i by simp [g,he.ne]]
        exact hf₃ j hj hna i he

end TwoPrimeWindows.Returns
