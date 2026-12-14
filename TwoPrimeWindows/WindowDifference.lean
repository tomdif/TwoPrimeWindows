module
public import TwoPrimeWindows.WindowPeriod
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Ring.Int

/-!
# Binary phase witnesses for cycles

Take a first difference in each of some chosen coordinates. Hold
all remaining phases at one. A bidirectional pair, or a set in
which every vertex has a one-way outgoing edge, gives a strictly
positive mixed difference. No search over the common period is needed.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Windows

open Finset
open scoped Classical

variable {ι : Type*} {S T : Finset ι} {q d : ι → ℕ} {P : ℕ} {i j : ι}

/-- Replace the windows at T by their endpoint differences. -/
noncomputable def mixed (S T : Finset ι) (q d : ι → ℕ) (P : ℕ) (a : ι → ℕ) : ℤ :=
  ∑ t ∈ range P, ∏ i ∈ S, if i ∈ T then endpoint (q i) (d i) t
    else block (q i) (d i) (t+a i)

private lemma mixed_step (h : Valid S q d P) (hi : i ∈ S) (hn : i ∉ T) (a : ι → ℕ) :
    mixed S (insert i T) q d P a =
    mixed S T q d P (Function.update a i 1) - mixed S T q d P (Function.update a i 0) := by
  unfold mixed
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  let g (j : ι) := if j ∈ T then endpoint (q j) (d j) t else block (q j) (d j) (t+a j)
  have he (b : ℕ) : (∏ j ∈ S.erase i, if j ∈ T then endpoint (q j) (d j) t
      else block (q j) (d j) (t+Function.update a i b j)) = ∏ j ∈ S.erase i, g j := by
    apply prod_congr rfl
    intro j hj
    simp only [g,Function.update_of_ne (mem_erase.mp hj).1]
  have ht : (∏ j ∈ S.erase i, if j ∈ insert i T then endpoint (q j) (d j) t
      else block (q j) (d j) (t+a j)) = ∏ j ∈ S.erase i, g j := by
    apply prod_congr rfl
    intro j hj
    simp only [g,mem_insert,(mem_erase.mp hj).1,false_or]
  simp only [← mul_prod_erase S _ hi,he,ht,mem_insert_self,↓reduceIte,
    hn,Function.update_self,add_zero,← sub_mul,step (h.size i hi) (h.lt i hi)]

/-- Equal counts on the Boolean cube force every nontrivial mixed
difference to vanish, including those on its faces. -/
theorem Binary.vanish (hb : Binary S q d P) (h : Valid S q d P)
    (ht : T ⊆ S) (hn : T.Nonempty) (a : ι → ℕ) (ha : ∀ i, a i ≤ 1) :
    mixed S T q d P a = 0 := by
  induction T using Finset.induction_on generalizing a with
  | empty => simp at hn
  | @insert i T hi ih =>
    rw [mixed_step h (ht (mem_insert_self ..)) hi,sub_eq_zero]
    have he (b : ℕ) (he : b ≤ 1) (j : ι) : Function.update a i b j ≤ 1 := by
      by_cases hj : j = i
      · simpa [hj] using he
      · simpa [Function.update_of_ne hj] using ha j
    rcases T.eq_empty_or_nonempty with rfl|hne
    · simpa only [mixed,notMem_empty,↓reduceIte,hits] using
        hb _ _ (he 1 le_rfl) (he 0 (by decide))
    · have ht' : T ⊆ S := (subset_insert ..).trans ht
      exact (ih ht' hne _ (he 1 le_rfl)).trans (ih ht' hne _ (he 0 (by decide))).symm

/-- Every common multiple contributes one. Nonnegative products on
T therefore suffice, even after multiplying by all the other windows. -/
lemma positive (h : Valid S q d P) (ht : T ⊆ S)
    (hp : ∀ t, 0 ≤ ∏ i ∈ T, endpoint (q i) (d i) t) :
    0 < mixed S T q d P (fun _ => 1) := by
  apply sum_pos'
  · intro t _
    rw [← prod_sdiff ht]
    apply mul_nonneg
    · apply prod_nonneg
      intro i hi
      simp only [(mem_sdiff.mp hi).2,↓reduceIte]
      exact block_nonneg ..
    · refine le_of_le_of_eq (hp t) (prod_congr rfl fun i hi => ?_)
      simp only [hi,↓reduceIte]
  · refine ⟨0,mem_range.mpr h.pos,prod_pos fun i hi => ?_⟩
    simp [block_one (h.size i hi) (h.lt i hi),endpoint,(h.size i hi).ne'.symm]

lemma Edge.exclude (he : Edge q d i j) {t : ℕ} (ht : t % q i = d i)
    (hj : Nat.gcd (q i) (q j) ∣ t % q j) : False := by
  have hd (r : ℕ) (hr : Nat.gcd (q i) (q j) ∣ r) :
      Nat.gcd (q i) (q j) ∣ t%r ↔ Nat.gcd (q i) (q j) ∣ t := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd t hr]
  apply he.2
  rw [← ht,hd _ (Nat.gcd_dvd_left ..)]
  exact (hd _ (Nat.gcd_dvd_right ..)).mp hj

lemma two_subset (hi : i ∈ S) (hj : j ∈ S) : ({i,j} : Finset ι) ⊆ S := by
  intro k hk
  rcases mem_insert.mp hk with rfl|he
  · exact hi
  · rwa [mem_singleton.mp he]

lemma pair_positive (h : Valid S q d P) (hi : i ∈ S) (hj : j ∈ S)
    (he : Edge q d i j) (hf : Edge q d j i) :
    0 < mixed S {i,j} q d P (fun _ => 1) := by
  apply positive (T:={i,j}) h (two_subset hi hj)
  intro t
  rw [prod_insert (show i ∉ ({j} : Finset ι) by simp [he.1]),prod_singleton]
  have hn (hi : t % q i = d i) (hj : t % q j = 0) : False :=
    he.exclude hi (by simp [hj])
  have hm (hj : t % q j = d j) (hi : t % q i = 0) : False :=
    hf.exclude hj (by simp [hi])
  unfold endpoint
  split_ifs <;> first | decide | exact (hn ‹_› ‹_›).elim | exact (hm ‹_› ‹_›).elim

theorem directed_positive (h : Valid S q d P) (ht : T ⊆ S)
    (he : ∀ i ∈ T, ∃ j ∈ T, Edge q d i j ∧ ¬ Edge q d j i) :
    0 < mixed S T q d P (fun _ => 1) := by
  apply positive h ht
  intro t
  by_cases hn : ∃ i ∈ T, t%q i = d i
  · obtain ⟨i,hi,hit⟩ := hn
    obtain ⟨j,hj,hf,hg⟩ := he i hi
    have hz : t%q j ≠ 0 := fun hu => hf.exclude hit (by simp [hu])
    have hd : t%q j ≠ d j := by
      intro hu
      apply hf.exclude hit
      rw [hu,Nat.gcd_comm]
      exact of_not_not fun h' => hg ⟨hf.1.symm,h'⟩
    exact le_of_eq (prod_eq_zero hj (by simp [endpoint,hz,hd])).symm
  · apply prod_nonneg
    intro i hi
    have hz : t%q i ≠ d i := fun he => hn ⟨i,hi,he⟩
    simp only [endpoint,hz,↓reduceIte,sub_zero]
    split <;> decide

end LocalTransfer.Dyadic.Profile.Windows
