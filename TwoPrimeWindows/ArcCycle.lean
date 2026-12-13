module
public import TwoPrimeWindows.CostPacking

/-!
# The first point beyond a closed arc

Use two oriented distances on a circle with p slots. The weak
distance to the starting point is zero. The positive distance
to it is p. A jump ends at the first occupied point of positive
distance strictly larger than p/s.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Cost

open Finset
open scoped Classical

namespace Arc

variable {s p x y z t h H : ℕ} {E C : Finset ℕ} {f : ℕ → ℕ}

def dist (p x y : ℕ) := if x ≤ y then y-x else p+y-x
def step (p x y : ℕ) := if x < y then y-x else p+y-x
def wrap (x y : ℕ) := if x < y then 0 else 1

lemma dist_self (p x : ℕ) : dist p x x = 0 := by simp [dist]
lemma step_self (p x : ℕ) : step p x x = p := by simp [step]

lemma dist_lt (hx : x < p) (hy : y < p) : dist p x y < p := by
  unfold dist
  split <;> omega

lemma dist_step (hn : y ≠ x) : dist p x y = step p x y := by
  unfold dist step
  split_ifs <;> omega

lemma step_range (hx : x < p) (hy : y < p) :
    0 < step p x y ∧ step p x y ≤ p := by
  unfold step
  split <;> omega

lemma step_sum (hx : x < p) :
    step p x y + x = y + p*wrap x y := by
  unfold step wrap
  split <;> simp only [mul_zero,mul_one] <;> omega

lemma step_unique (hy : y < p) (hz : z < p) (hx : x < p)
    (he : step p x y = step p x z) : y=z := by
  unfold step at he
  split_ifs at he <;> omega

lemma dist_unique (hy : y < p) (hz : z < p) (hx : x < p)
    (he : dist p x y = dist p x z) : y=z := by
  unfold dist at he
  split_ifs at he <;> omega

/-- When t is crossed before y, lengths add without a turn. -/
lemma split_step (hx : x < p) (ht : t < p) (hy : y < p)
    (he : dist p x t < step p x y) :
    dist p x t + step p t y = step p x y := by
  unfold dist step at *
  split_ifs at * <;> omega

lemma join_step (hx : x < p) (ht : t < p) (_hy : y < p)
    (he : dist p x t + step p t y ≤ p) :
    step p x y = dist p x t + step p t y := by
  unfold dist step at *
  split_ifs at * <;> omega

/-- A discrete antiderivative of the indicator of the jump. -/
lemma indicator (hx : x < p) (ht : t < p) (_hy : y < p) :
    (if dist p x t < step p x y then 1 else 0) + (if t < x then 1 else 0) =
      (if t < y then 1 else 0) + wrap x y := by
  unfold dist step wrap
  split_ifs <;> omega

/-- A finite self-map restricts to a permutation on a nonempty subset. -/
lemma cycle (he : E.Nonempty) (hf : ∀ x ∈ E, f x ∈ E) :
    ∃ C ⊆ E, C.Nonempty ∧ C.image f = C := by
  let A := E.powerset.filter fun C => C.Nonempty ∧ C.image f ⊆ C
  have ha : E ∈ A := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,he,
    image_subset_iff.mpr hf⟩
  obtain ⟨C,hc,hmin⟩ := A.exists_min_image Finset.card ⟨_,ha⟩
  obtain ⟨hs,hn,hi⟩ := mem_filter.mp hc
  have hd := mem_powerset.mp hs
  have hv : C.image f ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (hi.trans hd),hn.image _,
    image_mono f hi⟩
  exact ⟨C,hd,hn,eq_of_subset_of_card_le hi (hmin _ hv)⟩

structure Cycle (s p : ℕ) (E C : Finset ℕ) (f : ℕ → ℕ) : Prop where
  hs : 2 ≤ s
  grid : ∀ x ∈ E, x < p
  sub : C ⊆ E
  nonempty : C.Nonempty
  permutes : C.image f = C
  long : ∀ x ∈ C, p < s*step p x (f x)
  first : ∀ x ∈ C, ∀ y ∈ E, p < s*step p x y → step p x (f x) ≤ step p x y

theorem make (hs : 2 ≤ s) (he : E.Nonempty) (hp : ∀ y ∈ E, y < p) :
    ∃ C f, Cycle s p E C f := by
  have h (x : ℕ) : ∃ y, x ∈ E → y ∈ E ∧ p < s*step p x y ∧
      ∀ z ∈ E, p < s*step p x z → step p x y ≤ step p x z := by
    by_cases hx : x ∈ E
    · have hself : p < s*step p x x := by
        rw [step_self]
        have := hp x hx
        have := Nat.mul_le_mul_right p hs
        omega
      obtain ⟨y,hy,hm⟩ := (E.filter fun y => p < s*step p x y).exists_min_image (step p x)
        ⟨x,mem_filter.mpr ⟨hx,hself⟩⟩
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hy
      exact ⟨y,fun _ => ⟨h₁,h₂,fun z hz hh => hm _ (mem_filter.mpr ⟨hz,hh⟩)⟩⟩
    exact ⟨x,fun e => (hx e).elim⟩
  choose f hf using h
  obtain ⟨C,hc,hn,hf'⟩ := cycle (f:=f) he (fun x hx => (hf x hx).1)
  exact ⟨C,f,hs,hp,hc,hn,hf',fun x hx => (hf x (hc hx)).2.1,
    fun x hx => (hf x (hc hx)).2.2⟩

lemma Cycle.has (h : Cycle s p E C f) (hx : x ∈ C) : f x ∈ C := by
  have hm : f x ∈ C.image f := mem_image_of_mem _ hx
  rwa [h.permutes] at hm

lemma Cycle.inj (h : Cycle s p E C f) : Set.InjOn f (↑C) :=
  card_image_iff.mp (by rw [h.permutes])

lemma Cycle.small (h : Cycle s p E C f) (hx : x ∈ C) (hy : y ∈ E)
    (he : dist p x y < step p x (f x)) : s*dist p x y ≤ p := by
  by_cases hh : y=x
  · simp [hh,dist_self]
  rw [dist_step hh] at he ⊢
  exact le_of_not_gt (fun e => he.not_ge (h.first x hx y hy e))

end Arc

end LocalTransfer.Dyadic.Profile.Cost
