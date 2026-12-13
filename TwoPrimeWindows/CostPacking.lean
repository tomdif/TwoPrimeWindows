module
public import TwoPrimeWindows.CostIsolation
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max

/-!
# Two finite packing estimates for a circle

All coordinates and choices of an arc are discrete. The extra grid
point from using a closed arc is crucial in the strict bound.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Cost

open Finset
variable {s c q : ℕ} {A B : Finset ℤ}

/-- Take a largest fiber, keeping track of the exact ratio. -/
private lemma largest {α β : Type} [DecidableEq β] {T : Finset β} {D : Finset α}
    {f : α → β} (ht : T.Nonempty) (hf : Set.MapsTo f D T) :
    ∃ E : Finset α, E ⊆ D ∧ D.card ≤ T.card * E.card ∧
      ∀ x ∈ E, ∀ y ∈ E, f x = f y := by
  obtain ⟨b,_,hb⟩ := T.exists_max_image (fun b => (D.filter fun x => f x = b).card) ht
  refine ⟨_,filter_subset (fun x => f x = b) D,?_,?_⟩
  · rw [card_eq_sum_card_fiberwise hf]
    simpa using T.sum_le_card_nsmul _ _ hb
  · intro x hx y hy
    exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm

def Close (s c q : ℕ) (A : Finset ℤ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, Small s c q (x-y)

lemma Close.subset (h : Close s c q A) (he : B ⊆ A) : Close s c q B :=
  fun x hx y hy => h x (he hx) y (he hy)

private def color (s q : ℕ) (x : ℤ × ℕ) : ℤ :=
  (s*x.1 + x.2) % (s*q:ℤ)

private lemma collision {x y : ℤ} {i j : ℕ}
    (he : color s q (x,i) = color s q (y,j)) :
    (s*q:ℤ) ∣ s*(x-y)+((i:ℤ)-j) := by
  unfold color at he
  have h := (Int.modEq_iff_dvd (n := (s*q:ℤ))).mp he.symm
  change (s*q:ℤ) ∣ s*x+i-(s*y+j) at h
  convert h using 1
  ring

/-- Average closed arcs of length (q-c)/(sq) over the grid of denominator sq. -/
theorem arc_packing (hs : 2 ≤ s) (hq : 0 < q) (hc : c ≤ q) (A : Finset ℤ) :
    ∃ B ⊆ A, A.card*(q-c+1) ≤ s*q*B.card ∧ Close s c q B := by
  let D := A ×ˢ range (q-c+1)
  let T := (range (s*q)).image Int.ofNat
  have hs' : 0 < s := by omega
  have hpos : (0:ℤ) < (s*q:ℤ) := by positivity
  have ht : T.Nonempty := (nonempty_range_iff.mpr (by positivity)).image _
  have hf : Set.MapsTo (color s q) D T := by
    intro x _
    refine mem_image.mpr ⟨(color s q x).toNat,mem_range.mpr ?_,?_⟩
    · have h : color s q x < (s*q:ℤ) := Int.emod_lt_of_pos _ hpos
      rw [← Int.natCast_mul] at h hpos
      omega
    · have h : 0 ≤ color s q x := Int.emod_nonneg _ hpos.ne'
      exact Int.toNat_of_nonneg h
  obtain ⟨E,he,hcard,heq⟩ := largest ht hf
  have bound {x : ℤ} {i : ℕ} (hx : (x,i) ∈ E) : i ≤ q-c :=
    Nat.le_of_lt_succ (mem_range.mp (mem_product.mp (he hx)).2)
  have hi : Set.InjOn Prod.fst (↑E : Set (ℤ × ℕ)) := by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy (h : x = y)
    subst y
    have hd := collision (heq _ hx _ hy)
    simp only [sub_self,mul_zero,zero_add] at hd
    have he' : i = j := by
      by_contra hn
      have hle := Int.natAbs_le_of_dvd_ne_zero hd (by omega)
      rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at hle
      have hi' := bound hx
      have hj' := bound hy
      have hq' := Nat.mul_le_mul_right q hs
      omega
    rw [he']
  refine ⟨E.image Prod.fst, image_subset_iff.mpr fun x hx =>
    (mem_product.mp (he hx)).1,?_,?_⟩
  · have hT : T.card ≤ s*q := card_image_le.trans (card_range _).le
    rw [card_image_of_injOn hi]
    unfold D at hcard
    rw [card_product,card_range] at hcard
    exact hcard.trans (Nat.mul_le_mul_right _ hT)
  · intro x hx y hy
    obtain ⟨⟨x,i⟩,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨y,j⟩,hj,rfl⟩ := mem_image.mp hy
    obtain ⟨k,hk⟩ := collision (heq _ hi _ hj)
    refine ⟨x-y-(q:ℤ)*k,?_,?_⟩
    · exact ⟨-k,by dsimp; ring⟩
    · have h : (s:ℤ)*(x-y-(q:ℤ)*k) = (j:ℤ)-i := by
        calc
          _ = s*(x-y)+((i:ℤ)-j)-(s*q:ℤ)*k+((j:ℤ)-i) := by ring
          _ = _ := by rw [hk]; ring
      rw [← Int.natAbs_natCast s,← Int.natAbs_mul,h]
      have hi' := bound hi
      have hj' := bound hj
      omega

def Separated (s q : ℕ) (A : Finset ℤ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, Small s 0 q (x-y) → (q:ℤ) ∣ x-y

/-- If distinct centers are strictly more than 1/s apart, their
number is at most s-1. The argument works with repetitions. -/
theorem strict_packing (hs : 2 ≤ s) (hq : 0 < q) (h : Separated s q A) :
    (A.image fun z => z % (q:ℤ)).card < s := by
  let R := A.image fun z => z % (q:ℤ)
  obtain ⟨E,he,hm,hc⟩ := arc_packing hs hq (Nat.zero_le q) R
  have hona : E.card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    have hd := hc u hu v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (he hu)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (he hv)
    apply Int.modEq_iff_dvd.mpr
    apply h y hy x hx
    obtain ⟨z,hz,hh⟩ := hd.neg
    refine ⟨z,?_,hh⟩
    rw [← Int.modEq_iff_dvd]
    rw [← Int.modEq_iff_dvd] at hz
    exact ((show y ≡ y % (q:ℤ) [ZMOD (q:ℤ)] by
      change y % (q:ℤ) = y % (q:ℤ) % (q:ℤ)
      rw [Int.emod_emod]).sub (show x ≡ x % (q:ℤ) [ZMOD (q:ℤ)] by
      change x % (q:ℤ) = x % (q:ℤ) % (q:ℤ)
      rw [Int.emod_emod])).trans (by simpa using hz)
  change R.card < s
  by_contra! hn
  have h₁ := (Nat.mul_le_mul_right (q-0+1) hn).trans hm
  have h₂ := h₁.trans (Nat.mul_le_mul_left (s*q) hona)
  rw [Nat.sub_zero,Nat.mul_add,Nat.mul_one,Nat.mul_one] at h₂
  omega

/-- Retain a most frequent residue at a certified coordinate. -/
theorem strict_selection (hs : 2 ≤ s) (hq : 0 < q) (hc : c ≤ q)
    (h : Separated s q A) :
    ∃ B ⊆ A, A.card ≤ (s-1)*B.card ∧ Close s c q B := by
  rcases A.eq_empty_or_nonempty with he|he
  · subst A
    exact ⟨∅,by simp,by simp,by simp [Close]⟩
  let f := fun z : ℤ => z % (q:ℤ)
  obtain ⟨B,hB,hm,hf⟩ := largest (he.image f)
    (show Set.MapsTo f A (A.image f) from fun x hx => mem_image_of_mem _ hx)
  have hl : (A.image f).card < s := strict_packing hs hq h
  refine ⟨B,hB,hm.trans (Nat.mul_le_mul_right _ (by omega)),?_⟩
  intro x hx y hy
  have hd : (q:ℤ) ∣ x-y := Int.modEq_iff_dvd.mp (hf y hy x hx)
  exact ⟨0,by rw [zero_sub]; exact dvd_neg.mpr hd,by simpa using hc⟩

end LocalTransfer.Dyadic.Profile.Cost
