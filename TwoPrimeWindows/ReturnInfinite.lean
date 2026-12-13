module
public import TwoPrimeWindows.ReturnCompletion

/-!
# Scalar phases on an infinite expanding orbit

A nonzero frequency projection either becomes integral permanently
or contributes unbounded total variation. For a finite set of
frequencies the dichotomy is uniform after bounded deletions.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

variable {d b n H : ℕ} {x : ℕ → Fin d → ℝ} {k : Frequency d}
    {M : Finset (Frequency d)} {P : Finset ℕ}

namespace Orbit
variable (o : Orbit x b)
include o

/-- If no large phase occurs from n onwards, the phase is zero on
this whole tail. -/
lemma no_peaks (h : ∀ j ≥ n, 2*(b:ℝ)*circleDist (dot k (x j)) < 1) :
    ∀ j ≥ n, circleDist (dot k (x j)) = 0 := by
  intro j hj
  let u := circleDist (dot k (x j))
  have step (m : ℕ) : ((m:ℝ)+1)*u ≤ circleDist (dot k (x (j+m))) := by
    induction m with
    | zero => simp [u]
    | succ m ih =>
      have he := o.small_step (h (j+m) (by omega))
      have hh : u ≤ ((m:ℝ)+1)*u :=
        le_mul_of_one_le_left (circleDist_nonneg _) (by simp)
      rw [← Nat.add_assoc,Nat.cast_succ]
      linarith only [hh,ih,he]
  apply le_antisymm _ (circleDist_nonneg _)
  by_contra! hf
  obtain ⟨m,hm⟩ := exists_nat_gt (1/u)
  have hl : 1 < (m:ℝ)*u := (div_lt_iff₀ hf).mp hm
  have hp : 0 < u := hf
  linarith only [hl,hp,step m,circleDist_max (dot k (x (j+m)))]

lemma unbounded_variation
    (h : ¬ ∃ n : ℕ, ∀ j ≥ n, circleDist (dot k (x j)) = 0) (m : ℕ) :
    ∃ N, (m:ℝ) ≤ 2*(b:ℝ)*variation x (range N) k := by
  induction m with
  | zero => exact ⟨0,by simp [variation]⟩
  | succ m ih =>
    obtain ⟨N,hN⟩ := ih
    have hh : ∃ j ≥ N, 1 ≤ 2*(b:ℝ)*circleDist (dot k (x j)) := by
      by_contra! hn
      exact h ⟨N,o.no_peaks hn⟩
    obtain ⟨j,hj,he⟩ := hh
    have hu := mul_le_mul_of_nonneg_left (variation_mono (range_mono hj) x k)
      (by positivity : 0 ≤ 2*(b:ℝ))
    refine ⟨j+1,?_⟩
    rw [Nat.cast_succ,variation,sum_range_succ]
    unfold variation at hN hu
    linarith only [he,hu,hN]

/-- The cutoff depends on the point, unlike the bound on the number
of positions that can be omitted. -/
theorem settle (H : ℕ) (k : Frequency d) :
    ∃ N, ∀ n ≥ N, ∀ P : Finset ℕ, P.card ≤ H →
      variation x (range n \ P) k ≤ 1/8 → ∀ j ≥ n, circleDist (dot k (x j)) = 0 := by
  by_cases hh : ∃ n : ℕ, ∀ j ≥ n, circleDist (dot k (x j)) = 0
  · obtain ⟨N,hN⟩ := hh
    exact ⟨N,fun _ hn _ _ _ _ hj => hN _ (hn.trans hj)⟩
  obtain ⟨N,hN⟩ := o.unbounded_variation hh (2*b*(H+1))
  have hb : 0 < b := lt_of_lt_of_le (by decide : 0 < 2) ((o.lo 0).trans (o.hi 0))
  push_cast at hN
  have hv := le_of_mul_le_mul_left hN (by positivity : 0 < 2*(b:ℝ))
  refine ⟨N,?_⟩
  intro n hn P hp hl
  have ht := hv.trans (variation_mono (range_mono hn) x k)
  have hs : variation x (range n ∩ P) k ≤ (H:ℝ)*(1/2) :=
    (variation_const (fun j _ => circleDist_max (dot k (x j)))).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast
        (card_le_card (show range n ∩ P ⊆ P from inter_subset_right)).trans hp) (by norm_num))
  have he : variation x (range n \ P) k + variation x (range n ∩ P) k =
      variation x (range n) k := by
    rw [show range n \ P = range n \ (range n ∩ P) by ext; simp]
    exact sum_sdiff inter_subset_left
  exfalso
  linarith only [he,hs,hl,ht,Nat.cast_nonneg (α:=ℝ) H]

theorem settle_finite (M : Finset (Frequency d)) (H : ℕ) :
    ∃ N, ∀ n ≥ N, ∀ P : Finset ℕ, P.card ≤ H → ∀ k ∈ M,
      variation x (range n \ P) k ≤ 1/8 → ∀ j ≥ n, circleDist (dot k (x j)) = 0 := by
  choose N hN using o.settle H
  refine ⟨M.sup N,?_⟩
  intro n hn P hp k hk
  exact hN k n ((le_sup hk).trans hn) P hp

end Orbit

lemma variation_stops {m : ℕ} (hm : n ≤ m)
    (ht : ∀ j ≥ n, circleDist (dot k (x j)) = 0) (P : Finset ℕ) :
    variation x (range m \ P) k = variation x (range n \ P) k := by
  symm
  apply sum_subset (sdiff_subset_sdiff (range_mono hm) subset_rfl)
  intro j hj hj'
  apply ht
  exact le_of_not_gt (fun h => hj' (mem_sdiff.mpr ⟨mem_range.mpr h,(mem_sdiff.mp hj).2⟩))

variable {r D : ℕ} {J : Finset ℕ}

lemma Certificate.persist (h : Certificate x M b r D J (range n \ P))
    (ht : ∀ k ∈ M, variation x (range n \ P) k ≤ 1/8 →
      ∀ j ≥ n, circleDist (dot k (x j)) = 0) {m : ℕ} (hm : n ≤ m) :
    Controls x b r D J (range m \ P) := by
  intro z hz
  refine h z (fun k hk hv => ?_)
  rw [← variation_stops hm (ht k hk hv) P]
  exact hz k

/-- One finite set lies in an initial prefix and works unchanged
on every longer prefix. Its location may depend on the initial point. -/
theorem lasting_controls (hd : 1 ≤ d) (hr : 1 ≤ r) (o : Orbit x b) :
    ∃ n, ∃ P ⊆ range n, P.card ≤ correctionBound b r d ∧ ∃ J ⊆ P,
      ∀ m ≥ n, Controls x b r (returnDepth r d) J (range m \ P) := by
  obtain ⟨M,hM⟩ := certified_positions hd hr o
  obtain ⟨n,hn⟩ := o.settle_finite M (correctionBound b r d)
  obtain ⟨P,hp,hb,J,hj,h⟩ := hM n
  exact ⟨n,P,hp,hb,J,hj,fun _ hm => h.persist (hn n le_rfl P hb) hm⟩

lemma finite_prefix (U : Finset ℕ) : U ⊆ range (U.sup id + 1) := by
  intro j hj
  exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hj))

/-- Every finite word on the infinite orbit. The target and the
exterior word may use positions arbitrarily far beyond P. -/
theorem infinite_completions (hd : 1 ≤ d) (hr : 1 ≤ r) (o : Orbit x b) :
    ∃ P : Finset ℕ, P.card ≤ correctionBound b r d ∧ ∃ J ⊆ P,
      ∀ C A : Finset ℕ, Disjoint A P →
        2^J.card < 2^(returnDepth r d) * (completions x r P J A C).card := by
  obtain ⟨n,P,_,ht,J,hj,h⟩ := lasting_controls hd hr o
  refine ⟨P,ht,J,hj,?_⟩
  intro C A ha
  let m := (A ∪ C).sup id + 1
  have hu : A ∪ C ⊆ range (n+m) := (finite_prefix _).trans (range_mono (Nat.le_add_left ..))
  have hb : 1 ≤ b := le_trans (by decide : 1 ≤ 2) ((o.lo 0).trans (o.hi 0))
  apply (h _ (Nat.le_add_right n m)).count hb hj _ (subset_union_right.trans hu)
  exact fun _ hh => mem_sdiff.mpr ⟨hu (mem_union_left _ hh),disjoint_left.mp ha hh⟩

theorem infinite_completion (hd : 1 ≤ d) (hr : 1 ≤ r) (o : Orbit x b) :
    ∃ P : Finset ℕ, P.card ≤ correctionBound b r d ∧
      ∀ C A : Finset ℕ, Disjoint A P → ∃ B ⊆ P, ∀ i,
        circleDist (pointSum x A i + pointSum x B i - pointSum x C i) < 1/(r:ℝ) := by
  obtain ⟨P,ht,J,hj,h⟩ := infinite_completions hd hr o
  refine ⟨P,ht,?_⟩
  intro C A ha
  have hh := h C A ha
  have hm : 0 < (completions x r P J A C).card := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,mul_zero] at hh
    exact Nat.not_lt_zero _ hh
  obtain ⟨B,hB⟩ := card_pos.mp hm
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hB
  exact ⟨(C ∩ (P \ J)) ∪ B,union_subset (inter_subset_right.trans sdiff_subset)
    ((mem_powerset.mp h₁).trans hj),h₂⟩

end
end TwoPrimeWindows.Returns
