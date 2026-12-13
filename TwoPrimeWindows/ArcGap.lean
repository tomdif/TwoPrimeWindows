module
public import TwoPrimeWindows.ArcTurns

/-!
# Bounding the winding number

Suppose that every occupied point at distance at most p/s from an
occupied start is already within J slots. The tails of jumps beyond
J are disjoint, so the sum of lengths is at most J per jump plus p.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Cost

open Finset
open scoped Classical

namespace Arc

variable {s p x y t J K : ℕ} {E C : Finset ℕ} {f : ℕ → ℕ}

/-- No positive directed displacement in the gap from J to p/s. -/
def Gap (s p J : ℕ) (E : Finset ℕ) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, s*dist p x y ≤ p → dist p x y ≤ J

/-- Points in the tail of a jump have the same next occupied point. -/
lemma Cycle.next (h : Cycle s p E C f) (hg : Gap s p J E) (hx : x ∈ C)
    (ht : t < p) (hl : J ≤ dist p x t) (hu : dist p x t < step p x (f x))
    (hy : y ∈ E) : step p t (f x) ≤ step p t y := by
  have h₁ := h.inside hx
  have h₂ := h.inside (h.has hx)
  have h₃ := h.grid _ hy
  have h₄ := split_step h₁ ht h₂ hu
  have h₅ := (step_range h₁ h₂).2
  have h₆ := (step_range ht h₃).1
  by_contra! hn
  have he := join_step h₁ ht h₃ (by omega)
  have hd : step p x y < step p x (f x) := by omega
  have hy' : y ≠ x := by
    intro hh
    rw [hh,step_self] at hd
    omega
  have hv : dist p x y < step p x (f x) := by rwa [dist_step hy']
  have hj := hg x (h.sub hx) y hy (h.small hx hy hv)
  rw [dist_step hy'] at hj
  omega

lemma Cycle.unique (h : Cycle s p E C f) (hg : Gap s p J E) (ht : t < p) :
    (C.filter fun x => J ≤ dist p x t ∧ dist p x t < step p x (f x)).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,h₁,h₂⟩ := mem_filter.mp hx
  obtain ⟨hy,h₃,h₄⟩ := mem_filter.mp hy
  apply h.inj hx hy
  apply step_unique (h.inside (h.has hx)) (h.inside (h.has hy)) ht
  exact le_antisymm (h.next hg hx ht h₁ h₂ (h.sub (h.has hy)))
    (h.next hg hy ht h₃ h₄ (h.sub (h.has hx)))

lemma front (hx : x < p) (J : ℕ) :
    ((range p).filter fun t => dist p x t < J).card ≤ J := by
  let S := (range p).filter fun t => dist p x t < J
  have ht (t : ℕ) (hh : t ∈ S) : t < p := mem_range.mp (mem_filter.mp hh).1
  have hi : Set.InjOn (dist p x) (↑S) :=
    fun _ hy _ hz => dist_unique (ht _ hy) (ht _ hz) hx
  have hh : S.image (dist p x) ⊆ range J :=
    image_subset_iff.mpr fun _ he => mem_range.mpr (mem_filter.mp he).2
  simpa only [card_image_of_injOn hi,card_range] using card_le_card hh

theorem Cycle.tail_bound (h : Cycle s p E C f) (hg : Gap s p J E) :
    turns C f * p ≤ C.card*J+p := by
  have hmain : turns C f * p = ∑ x ∈ C, ∑ t ∈ range p,
      if dist p x t < step p x (f x) then 1 else 0 := by
    rw [sum_comm]
    have he : ∑ t ∈ range p, (∑ x ∈ C, if dist p x t < step p x (f x) then 1 else 0) =
        ∑ _t ∈ range p, turns C f :=
      sum_congr rfl (fun t ht => h.passes (mem_range.mp ht))
    rw [he,sum_const,card_range,smul_eq_mul,mul_comm]
  let a := fun x t => if dist p x t < J then 1 else 0
  let b := fun x t => if J ≤ dist p x t ∧ dist p x t < step p x (f x) then 1 else 0
  rw [hmain]
  calc
    _ ≤ ∑ x ∈ C, ∑ t ∈ range p, (a x t+b x t) := by
      apply sum_le_sum
      intro x hx
      apply sum_le_sum
      intro t ht
      unfold a b
      split_ifs <;> omega
    _ = (∑ x ∈ C, ∑ t ∈ range p, a x t) + ∑ t ∈ range p, ∑ x ∈ C, b x t := by
      simp only [sum_add_distrib]
      rw [sum_comm (s:=C) (t:=range p) (f:=b)]
    _ ≤ _ := by
      apply Nat.add_le_add
      · apply sum_le_card_nsmul _ _ _
        intro x hx
        simpa [a] using front (h.inside hx) J
      calc
        _ ≤ ∑ _t ∈ range p, (1:ℕ) := by
          apply sum_le_sum
          intro t ht
          simpa [b] using h.unique hg (mem_range.mp ht)
        _ = _ := by simp

/-- Below the next regular polygon threshold the number of turns is at most K. -/
theorem Cycle.turn_bound (h : Cycle s p E C f) (hg : Gap s p J E)
    (hj : s*J ≤ p) (hk : (s*(K+1)-1)*J < K*p) :
    turns C f ≤ K := by
  by_contra! hn
  let n := turns C f-(K+1)
  have he : turns C f = K+1+n := by unfold n; omega
  have hu := h.strict
  rw [he,mul_add s (K+1)] at hu
  have hx : C.card ≤ (s*(K+1)-1)+s*n := by
    have := h.hs
    rw [mul_add s K,mul_one] at hu ⊢
    omega
  have hr : C.card*J < (K+n)*p := by
    calc
      _ ≤ ((s*(K+1)-1)+s*n)*J := Nat.mul_le_mul_right _ hx
      _ = (s*(K+1)-1)*J+n*(s*J) := by ring
      _ < K*p+n*p := Nat.add_lt_add_of_lt_of_le hk (Nat.mul_le_mul_left _ hj)
      _ = _ := by rw [add_mul]
  have ht := h.tail_bound hg
  rw [he,add_mul,add_mul,one_mul] at ht
  rw [add_mul] at hr
  omega

theorem Cycle.list_bound (h : Cycle s p E C f)
    (hk : ∀ x ∈ E, (E.filter fun y => s*dist p x y ≤ p).card ≤ K) :
    turns C f ≤ K := by
  have hu (x : ℕ) (hx : x ∈ C) : (across p x (f x) E id).card ≤ K := by
    apply le_trans _ (hk _ (h.sub hx))
    apply card_le_card
    intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy,h.small hx hy he⟩
  have hmass := h.mass (A:=E) (v:=id) h.grid
  have he := card_pos.mpr (h.nonempty.mono h.sub)
  apply Nat.le_of_mul_le_mul_right _ he
  rw [← hmass]
  exact (sum_le_card_nsmul _ _ _ hu).trans
    ((Nat.mul_le_mul_right _ (card_le_card h.sub)).trans (Nat.mul_comm _ _).le)

end Arc

end LocalTransfer.Dyadic.Profile.Cost
