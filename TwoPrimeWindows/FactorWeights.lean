module
public import TwoPrimeWindows.FactorControl
public import TwoPrimeWindows.ReturnTrace

/-!
# Weights on the uncovered runs of a circle orbit

A weight of one marks a position. After retaining the marks and
their successors, the remaining weights grow by integral factors
until the next mark. The estimates here concern only that growth.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

variable {b m n j : ℕ} {P U D W : Finset ℕ}

/-- After a small weight at a positive index, the next weight
is prescribed if the preceding weight was also small. -/
structure Weights (b : ℕ) where
  value : ℕ → ℝ
  a : ℕ → ℕ
  nonneg : ∀ j, 0 ≤ value j
  lo : ∀ j, 2 ≤ a j
  hi : ∀ j, a j ≤ b
  step : ∀ j, j ≠ 0 → value (j-1) < 1 → value j < 1 → value (j+1) = a j * value j

/-- Growth along a run bounds its sum by a multiple of its last entry. -/
lemma sum_ends {f : ℕ → ℝ} {ρ : ℝ} (hρ : 1 ≤ ρ) (hf : ∀ j, 0 ≤ f j)
    (hu : ∀ j ∈ U, j+1 ∈ U → ρ*f j ≤ (ρ-1)*f (j+1)) :
    ∑ j ∈ U, f j ≤ ρ * ∑ j ∈ ends U, f j := by
  let J := U \ ends U
  have hu' (j : ℕ) (hj : j ∈ J) : j+1 ∈ U := by
    obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
    exact by_contra fun h => hn (mem_ends.mpr ⟨hj,h⟩)
  have hi : Set.InjOn (fun j : ℕ => j+1) ↑J := fun _ _ _ _ h => Nat.add_right_cancel h
  have hs : J.image (fun j => j+1) ⊆ U := by
    intro j hj
    obtain ⟨i,he,rfl⟩ := mem_image.mp hj
    exact hu' i he
  have hw := sum_le_sum (s:=J) (fun j hj => hu j (mem_sdiff.mp hj).1 (hu' j hj))
  rw [← mul_sum,← mul_sum,← sum_image hi] at hw
  have he := hw.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => hf j)) (sub_nonneg.mpr hρ))
  have hq : (∑ j ∈ J, f j) + ∑ j ∈ ends U, f j = ∑ j ∈ U, f j :=
    sum_sdiff (filter_subset ..)
  linarith only [congrArg (ρ * ·) hq,he]

lemma ends_erase (h : j ∈ ends U) : (ends (U.erase j)).card ≤ (ends U).card := by
  have hs : ends (U.erase j) ⊆ insert (j-1) ((ends U).erase j) := by
    intro i hi
    obtain ⟨hi,hh⟩ := mem_ends.mp hi
    obtain ⟨hne,hi⟩ := mem_erase.mp hi
    by_cases he : i+1 = j
    · exact mem_insert.mpr (.inl (by omega))
    exact mem_insert.mpr (.inr (mem_erase.mpr ⟨hne,mem_ends.mpr
      ⟨hi,fun he' => hh (mem_erase.mpr ⟨he,he'⟩)⟩⟩))
  have hu := (card_le_card hs).trans (card_insert_le ..)
  rw [card_erase_of_mem h] at hu
  have := card_pos.mpr (show (ends U).Nonempty from ⟨j,h⟩)
  omega

/-- A bounded additive error in total weight costs a bounded number
of further positions, even on arbitrarily long inputs. -/
lemma reduce_mass_step {f : ℕ → ℝ} {τ s : ℝ} (hs0 : 0 ≤ s) (hτ : 0 < τ)
    (hf : ∀ j, 0 ≤ f j) (he : ((ends U).card:ℝ)*2*s ≤ τ)
    (hu : ∀ j ∈ U, j+1 ∈ U → 2*f j ≤ f (j+1))
    (ht : ∑ j ∈ U, f j < τ + (n:ℝ)*s) :
    ∃ A ⊆ U, A.card ≤ n ∧ ∑ j ∈ U \ A, f j < τ := by
  induction n generalizing U with
  | zero => exact ⟨∅,empty_subset _,by simp,by simpa using ht⟩
  | succ n ih =>
    rcases lt_or_ge (∑ j ∈ U, f j) τ with h|h
    · exact ⟨∅,empty_subset _,by simp,by simpa using h⟩
    have hh := sum_ends (ρ:=2) (U:=U) (by norm_num) hf (by norm_num; exact hu)
    have hj : ∃ j ∈ ends U, s ≤ f j := by
      by_contra! hn
      have hne : (ends U).Nonempty := by
        by_contra! h'
        rw [h',sum_empty] at hh
        linarith only [hh,h,hτ]
      have hs := sum_lt_sum_of_nonempty hne hn
      rw [sum_const,nsmul_eq_mul] at hs
      linarith only [hs,hh,he,h]
    obtain ⟨j,hj,hlo⟩ := hj
    have hm := (mem_ends.mp hj).1
    have hs := sum_erase_add U f hm
    have he' : ((ends (U.erase j)).card:ℝ)*2*s ≤ τ := by
      have hle : ((ends (U.erase j)).card:ℝ) ≤ (ends U).card := by exact_mod_cast ends_erase hj
      linarith only [he,mul_le_mul_of_nonneg_right hle hs0]
    have hu' : ∀ i ∈ U.erase j, i+1 ∈ U.erase j → 2*f i ≤ f (i+1) :=
      fun i hi hi' => hu i (mem_erase.mp hi).2 (mem_erase.mp hi').2
    push_cast at ht
    obtain ⟨A,ha,hc,hr⟩ := ih he' hu' (by linarith only [ht,hlo,hs])
    refine ⟨insert j A,insert_subset hm (ha.trans (erase_subset ..)),
      (card_insert_le ..).trans (Nat.add_le_add_right hc _),?_⟩
    rwa [show U \ insert j A = U.erase j \ A by ext; simp; tauto]

lemma reduce_mass {f : ℕ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hf : ∀ j, 0 ≤ f j) (he : ((ends U).card:ℝ) ≤ 6*τ)
    (hu : ∀ j ∈ U, j+1 ∈ U → 2*f j ≤ f (j+1))
    (ht : ∑ j ∈ U, f j < τ + (n:ℝ)/12) :
    ∃ A ⊆ U, A.card ≤ n ∧ ∑ j ∈ U \ A, f j < τ := by
  exact reduce_mass_step (s:=1/12) (by norm_num) hτ hf (by linarith only [he]) hu
    (by linarith only [ht])

/-- Deleting some right endpoints cannot create more runs. -/
lemma ends_truncate (hd : D ⊆ ends U) :
    (ends (U \ D)).card ≤ (ends U).card := by
  induction D using Finset.induction_on generalizing U with
  | empty => simp
  | @insert j D hn ih =>
    have hj := hd (mem_insert_self ..)
    have hs : D ⊆ ends (U.erase j) := by
      intro i hi
      obtain ⟨h,h'⟩ := mem_ends.mp (hd (mem_insert_of_mem hi))
      have hne : i ≠ j := fun he => hn (he ▸ hi)
      exact mem_ends.mpr ⟨mem_erase.mpr ⟨hne,h⟩,fun ht => h' (mem_erase.mp ht).2⟩
    rw [show U \ insert j D = U.erase j \ D by ext; simp; tauto]
    exact (ih hs).trans (ends_erase hj)

namespace Weights

variable (w : Weights b)

def clean (j : ℕ) := j ≠ 0 ∧ w.value (j-1) < 1 ∧ w.value j < 1

def marks (m : ℕ) := (range m).filter fun i => 1 ≤ w.value i

def initial (m : ℕ) := insert m (guard (w.marks m))

def openSlots (m : ℕ) := range (m+1) \ w.initial m

def before (m : ℕ) := (ends (w.openSlots m)).filter fun i => i+1 < m

def last (m : ℕ) := ends (w.openSlots m) \ w.before m

def nextWeight (j : ℕ) := w.value (j+1)

@[simp] lemma mem_marks : j ∈ w.marks m ↔ j < m ∧ 1 ≤ w.value j := by simp [marks]

lemma initial_sub (m : ℕ) : w.initial m ⊆ range (m+1) := by
  intro j hj
  rcases mem_insert.mp hj with rfl|hj
  · exact mem_range.mpr (Nat.lt_succ_self _)
  rcases mem_insert.mp hj with rfl|hj
  · exact mem_range.mpr (Nat.zero_lt_succ _)
  rcases mem_union.mp hj with hj|hj
  · exact mem_range.mpr ((w.mem_marks.mp hj).1.trans (Nat.lt_succ_self _))
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  exact mem_range.mpr (Nat.succ_lt_succ (w.mem_marks.mp hi).1)

lemma initial_count (m : ℕ) : (w.initial m).card ≤ 2*(w.marks m).card+2 :=
  (card_insert_le ..).trans (Nat.add_le_add_right (guard_card _) _)

@[simp] lemma mem_openSlots : j ∈ w.openSlots m ↔ j < m ∧ w.clean j := by
  simp only [openSlots,initial,guard,mem_sdiff,mem_insert,mem_union,
    mem_range,mem_image,mem_marks,clean]
  constructor
  · rintro ⟨hj,hn⟩
    have h₁ : j ≠ m := fun h => hn (.inl h)
    have h₂ : j ≠ 0 := fun h => hn (.inr (.inl h))
    refine ⟨by omega,h₂,lt_of_not_ge ?_,lt_of_not_ge ?_⟩
    · intro h
      exact hn (.inr (.inr (.inr ⟨j-1,⟨by omega,h⟩,by omega⟩)))
    exact fun h => hn (.inr (.inr (.inl ⟨by omega,h⟩)))
  · rintro ⟨hj,h₁,h₂,h₃⟩
    refine ⟨by omega,?_⟩
    rintro (h|h|⟨_,h⟩|⟨i,⟨_,h⟩,rfl⟩)
    · omega
    · contradiction
    · exact h₃.not_ge h
    · exact h₂.not_ge (by simpa using h)

lemma grows (hj : w.clean j) : w.nextWeight j = (w.a j:ℝ)*w.value j :=
  w.step j hj.1 hj.2.1 hj.2.2

lemma twice (hj : w.clean j) : 2*w.value j ≤ w.nextWeight j := by
  rw [w.grows hj]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast w.lo j) (w.nonneg j)

lemma before_sub (m : ℕ) : w.before m ⊆ ends (w.openSlots m) := filter_subset ..

lemma before_open (m : ℕ) : w.before m ⊆ w.openSlots m :=
  (w.before_sub _).trans (filter_subset ..)

lemma last_open (m : ℕ) : w.last m ⊆ w.openSlots m := sdiff_subset.trans (filter_subset ..)

lemma last_eq (hj : j ∈ w.last m) : j+1 = m := by
  obtain ⟨he,hn⟩ := mem_sdiff.mp hj
  have := (w.mem_openSlots.mp (mem_ends.mp he).1).1
  have : ¬ j+1 < m := fun h => hn (mem_filter.mpr ⟨he,h⟩)
  omega

lemma last_count (m : ℕ) : (w.last m).card ≤ 1 := by
  rw [card_le_one]
  intro i hi j hj
  exact Nat.add_right_cancel ((w.last_eq hi).trans (w.last_eq hj).symm)

lemma before_mark (hj : j ∈ w.before m) : j+1 ∈ w.marks m := by
  obtain ⟨he,hr⟩ := mem_filter.mp hj
  obtain ⟨ho,hn⟩ := mem_ends.mp he
  have h₁ := (w.mem_openSlots.mp ho).2.2.2
  apply w.mem_marks.mpr
  refine ⟨hr,le_of_not_gt fun h => hn (w.mem_openSlots.mpr ⟨hr,by omega,?_,h⟩)⟩
  simpa using h₁

lemma before_image (m : ℕ) : (w.before m).image (fun j => j+1) ⊆ w.marks m := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact w.before_mark hj

lemma before_count (m : ℕ) : (w.before m).card ≤ (w.marks m).card := by
  have hi : Set.InjOn (fun i : ℕ => i+1) ↑(w.before m) :=
    fun _ _ _ _ h => Nat.add_right_cancel h
  exact (card_image_of_injOn hi).symm.le.trans (card_le_card (w.before_image m))

lemma before_total (m : ℕ) :
    ∑ j ∈ w.before m, w.nextWeight j ≤ ∑ i ∈ w.marks m, w.value i := by
  have hi : Set.InjOn (fun i : ℕ => i+1) ↑(w.before m) :=
    fun _ _ _ _ h => Nat.add_right_cancel h
  have h := sum_le_sum_of_subset_of_nonneg (w.before_image m)
    (f:=w.value) (fun i _ _ => w.nonneg i)
  rw [sum_image hi] at h
  exact h

lemma before_step (hj : j ∈ w.before (m+1)) : j ∈ w.before m ∪ w.last m := by
  rw [last,union_sdiff_of_subset (w.before_sub m)]
  obtain ⟨he,hr⟩ := mem_filter.mp hj
  obtain ⟨ho,hn⟩ := mem_ends.mp he
  rw [mem_ends,w.mem_openSlots,w.mem_openSlots]
  rw [w.mem_openSlots] at ho hn
  exact ⟨⟨by omega,ho.2⟩,fun h => hn ⟨by omega,h.2⟩⟩

lemma before_last (m : ℕ) : Disjoint (w.before m) (w.last m) :=
  disjoint_left.mpr fun _ h he => (mem_sdiff.mp he).2 h

lemma open_bound {ρ : ℝ} (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 2)
    (hr : ∀ j, ρ ≤ (ρ-1)*(w.a j:ℝ)) (m : ℕ) :
    ∑ j ∈ w.openSlots m, w.nextWeight j ≤
    (∑ j ∈ w.before m, w.nextWeight j) + ρ*(∑ j ∈ w.before m, w.value j) +
      (∑ j ∈ w.last m, w.nextWeight j) + 2 := by
  let U := w.openSlots m
  let F := ends U
  have h₁ : ∑ j ∈ U, w.value j ≤ ρ*∑ j ∈ F, w.value j := by
    apply sum_ends hρ w.nonneg
    intro j hj _
    change _ ≤ (ρ-1)*w.nextWeight j
    rw [w.grows (w.mem_openSlots.mp hj).2,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hr j) (w.nonneg j)
  have hs : (U \ F).image (fun i => i+1) ⊆ U := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact by_contra fun h => hn (mem_ends.mpr ⟨hi,h⟩)
  have hi : Set.InjOn (fun i : ℕ => i+1) ↑(U \ F) :=
    fun _ _ _ _ h => Nat.add_right_cancel h
  have h₂ := sum_le_sum_of_subset_of_nonneg hs (f:=w.value) (fun i _ _ => w.nonneg i)
  rw [sum_image hi] at h₂
  change ∑ j ∈ U \ F, w.nextWeight j ≤ ∑ j ∈ U, w.value j at h₂
  have h₃ : (∑ j ∈ U \ F, w.nextWeight j) + ∑ j ∈ F, w.nextWeight j =
      ∑ j ∈ U, w.nextWeight j := sum_sdiff (filter_subset ..)
  have h₄ : ∑ j ∈ w.last m, w.value j ≤ 1 := by
    apply (sum_le_sum (g:=fun _ => (1:ℝ)) (fun j hj =>
      (w.mem_openSlots.mp (w.last_open m hj)).2.2.2.le)).trans
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast w.last_count m
  have h₅ : (∑ j ∈ w.last m, w.value j) + ∑ j ∈ w.before m, w.value j =
      ∑ j ∈ F, w.value j := sum_sdiff (w.before_sub m)
  have h₆ : (∑ j ∈ w.last m, w.nextWeight j) + ∑ j ∈ w.before m, w.nextWeight j =
      ∑ j ∈ F, w.nextWeight j := sum_sdiff (w.before_sub m)
  change ∑ j ∈ U, w.nextWeight j ≤ _
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left h₄ (by linarith : 0 ≤ ρ),
    congrArg (ρ * ·) h₅,h₆,hρ']

end Weights

end Factor.Scalar

end
end TwoPrimeWindows.Returns
