module
public import TwoPrimeWindows.ReturnMean
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi

/-!
# Frequency packing for the two sparse operations

Retain all sums formed up to the current step and a phase bound on
the surviving positions. A witness separates the new translates.
This avoids storing the full sequence of earlier frequencies.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

variable {B d n m T j : ℕ} {η ε y z : ℝ} {I J : Finset ℕ}
    {x : ℕ → Fin d → ℝ} {k p : Frequency d}

@[simp] lemma circleDist_zero : circleDist 0 = 0 := by
  rw [circleDist,lift_unique 0 (by norm_num) (by norm_num)]
  norm_num

lemma circleDist_add (y z : ℝ) :
    circleDist (y+z) ≤ circleDist y + circleDist z := by
  rw [← close_iff]
  refine ⟨⌊y+1/2⌋ + ⌊z+1/2⌋,?_⟩
  rw [Int.cast_add,show y+z-(↑⌊y+1/2⌋+↑⌊z+1/2⌋) = lift y + lift z by unfold lift; ring]
  exact abs_add_le ..

lemma circleDist_int (a : ℤ) (y : ℝ) :
    circleDist (a*y) ≤ |(a:ℝ)| * circleDist y :=
  close_iff.mp ((close_iff.mpr (le_refl (circleDist y))).smul (le_refl |(a:ℝ)|))

lemma small_multiple {a : ℤ} (ha : a ≠ 0) (hh : |(a:ℝ)| ≤ (m:ℝ))
    (ht : (m:ℝ)*circleDist y < 1/2) :
    circleDist y ≤ circleDist (a*y) := by
  have hl : 1 ≤ |(a:ℝ)| := by
    have : (1:ℤ) ≤ |a| := by have := abs_pos.mpr ha; omega
    exact_mod_cast this
  have he : (a:ℝ)*y - ↑(a * ⌊y+1/2⌋) = (a:ℝ)*lift y := by
    rw [lift,Int.cast_mul,mul_sub]
  have h0 := mul_le_mul_of_nonneg_right hh (circleDist_nonneg y)
  have hb : |(a:ℝ)*y - ↑(a * ⌊y+1/2⌋)| < 1/2 := by
    rw [he,abs_mul]
    exact h0.trans_lt ht
  rw [circleDist,circleDist,lift_unique _ (abs_lt.mp hb).1.le (abs_lt.mp hb).2,he,abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) hl

def translated (k : Frequency d) (u : Frequency d × ℕ) : Frequency d :=
  fun i => u.1 i + u.2 * k i

lemma dot_translate (p k : Frequency d) (a : ℕ) (y : Fin d → ℝ) :
    dot (translated k (p,a)) y = dot p y + (a:ℝ) * dot k y := by
  simp only [dot,translated,Int.cast_add,Int.cast_mul,Int.cast_natCast,
    add_mul,mul_assoc,sum_add_distrib,mul_sum]

lemma translate_eq {p q k : Frequency d} {a c : ℕ} (y : Fin d → ℝ)
    (he : translated k (p,a) = translated k (q,c)) :
    circleDist (↑((a:ℤ)-c) * dot k y) ≤ circleDist (dot q y) + circleDist (dot p y) := by
  have h := congrArg (fun l => dot l y) he
  simp only [dot_translate] at h
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,
    show ((a:ℝ)-c)*dot k y = dot q y - dot p y by linarith only [h],← close_iff]
  exact (close_iff.mpr le_rfl).sub (close_iff.mpr le_rfl)

/-- The last three parameters are the digit bound, per-step error
and number of selected frequencies. -/
structure Packed (x : ℕ → Fin d → ℝ) (B : ℕ) (I : Finset ℕ)
    (m : ℕ) (η : ℝ) (n : ℕ) : Prop where
  witness : ∃ P : Finset (Frequency d), P.card = (m+1)^n ∧
    (∀ p ∈ P, ∀ i, |p i| ≤ (↑(n*m*B):ℤ)) ∧
    (∀ p ∈ P, ∀ j ∈ I, circleDist (dot p (x j)) ≤ (n:ℝ)*m*η)

namespace Packed

lemma start : Packed x B I m η 0 := by
  exact ⟨{0},by simp⟩

lemma mono (h : Packed x B I m η n) (hs : J ⊆ I) : Packed x B J m η n := by
  obtain ⟨P,hP,hb,hc⟩ := h.witness
  exact ⟨P,hP,hb,fun p hp j hj => hc p hp j (hs hj)⟩

theorem bound (h : Packed x B I m η n) : (m+1)^n ≤ (2*(n*m*B)+1)^d := by
  obtain ⟨P,hP,hb,_⟩ := h.witness
  let N : ℤ := n*m*B
  have hs : P ⊆ Fintype.piFinset (fun _ : Fin d => Icc (-N) N) :=
    fun p hp => Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr
      (by simpa only [N,Nat.cast_mul] using abs_le.mp (hb p hp i))
  have hz : (Icc (-N) N).card = 2*(n*m*B)+1 := by
    rw [Int.card_Icc]
    have he : N = (↑(n*m*B):ℤ) := by simp [N]
    rw [he]
    omega
  have hc := card_le_card hs
  rw [hP,Fintype.card_piFinset] at hc
  simpa only [hz,prod_const,card_univ,Fintype.card_fin] using hc

lemma advance (h : Packed x B I m η n) (hs : J ⊆ I)
    (hb : ∀ i, |(k i:ℝ)| ≤ B) (hj : j ∈ I)
    (sep : ∀ a : ℤ, a ≠ 0 → |a| ≤ (m:ℤ) →
      2*((n:ℝ)*m*η) < circleDist (a*dot k (x j)))
    (small : ∀ l ∈ J, circleDist (dot k (x l)) ≤ η) :
    Packed x B J m η (n+1) := by
  obtain ⟨P,hP,hbP,hc⟩ := h.witness
  let A := P ×ˢ range (m+1)
  have hi : Set.InjOn (translated k) ↑A := by
    rintro ⟨p,a⟩ hp ⟨q,c⟩ hq he
    obtain ⟨hp,ha⟩ := mem_product.mp hp
    obtain ⟨hq,hc'⟩ := mem_product.mp hq
    have ha' := mem_range.mp ha
    have hc'' := mem_range.mp hc'
    have hac : a = c := by
      by_contra hn
      have hsep := sep ((a:ℤ)-c) (by omega) (by rw [abs_le]; omega)
      linarith only [hsep,translate_eq (x j) he,hc p hp j hj,hc q hq j hj]
    subst c
    have : p = q := funext fun i =>
      add_right_cancel (show p i + (a:ℤ)*k i = q i + (a:ℤ)*k i from congrFun he i)
    rw [this]
  refine ⟨(A.image (translated k)),?_,?_,?_⟩
  · rw [card_image_iff.mpr hi,card_product,hP,card_range,pow_succ]
  · intro q hq i
    obtain ⟨⟨p,a⟩,hu,rfl⟩ := mem_image.mp hq
    obtain ⟨hp,ha⟩ := mem_product.mp hu
    have ha' : a ≤ m := Nat.le_of_lt_succ (mem_range.mp ha)
    have hb' : |k i| ≤ (B:ℤ) := by exact_mod_cast hb i
    apply (abs_add_le ..).trans
    simp only [abs_mul,Nat.abs_cast,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    have hh := hbP p hp i
    push_cast at hh
    calc
      _ ≤ (n:ℤ)*m*B + m*B := add_le_add hh
        (mul_le_mul (by exact_mod_cast ha') hb' (abs_nonneg _) (by positivity))
      _ = _ := by ring
  · intro q hq l hl
    obtain ⟨⟨p,a⟩,hu,rfl⟩ := mem_image.mp hq
    obtain ⟨hp,ha⟩ := mem_product.mp hu
    have ha' : a ≤ m := Nat.le_of_lt_succ (mem_range.mp ha)
    have ha₀ : |((a:ℤ):ℝ)| ≤ (m:ℝ) := by
      rw [Int.cast_natCast,abs_of_nonneg (by positivity)]
      exact_mod_cast ha'
    have hh := close_iff.mp ((close_iff.mpr (small l hl)).smul ha₀)
    rw [Int.cast_natCast] at hh
    rw [dot_translate]
    apply (circleDist_add ..).trans
    apply (add_le_add (hc p hp l (hs hl)) hh).trans
    rw [Nat.cast_succ]
    exact le_of_eq (by ring)

end Packed

lemma norm_unit_multiple {a : ℤ} (ha : a ≠ 0) (hu : |a| ≤ (1:ℤ)) (y : ℝ) :
    circleDist y ≤ circleDist (a*y) := by
  have hw := circleDist_int a (a*y)
  have hs : a = 1 ∨ a = -1 := by have := abs_le.mp hu; omega
  rcases hs with rfl|rfl
  · simp
  · simpa using hw

lemma peak_of_variation {v R : ℕ} (hv : I.card ≤ v) (he : 0 ≤ ε)
    (he' : (v:ℝ)*(2*(R*ε)) ≤ 1/8) (hw : 1/8 < variation x I k) :
    ∃ j ∈ I, 2*(R*ε) < circleDist (dot k (x j)) := by
  by_contra! h0
  apply hw.not_ge
  apply (sum_le_sum h0).trans
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hv) (by positivity)).trans he'

lemma Packed.binary_peak {R : ℕ} (h : Packed x B I 1 ε n)
    (hn : n ≤ R) (he : 0 ≤ ε)
    (hs : J ⊆ I) (hb : ∀ i, |(k i:ℝ)| ≤ B)
    (hex : ∃ j ∈ I, 2*((R:ℝ)*ε) < circleDist (dot k (x j)))
    (hc : ∀ l ∈ J, circleDist (dot k (x l)) ≤ ε) :
    Packed x B J 1 ε (n+1) := by
  obtain ⟨j,hj,hj'⟩ := hex
  refine h.advance hs hb hj ?_ hc
  intro a ha hu
  norm_num only [Nat.cast_one,mul_one] at *
  apply lt_of_le_of_lt _ (hj'.trans_le (norm_unit_multiple ha hu _))
  gcongr

lemma Packed.binary {v R : ℕ} (h : Packed x B I 1 ε n)
    (hv : I.card ≤ v) (hn : n ≤ R) (he : 0 ≤ ε) (he' : (v:ℝ)*(2*(R*ε)) ≤ 1/8)
    (hs : J ⊆ I) (hb : ∀ i, |(k i:ℝ)| ≤ B) (hw : 1/8 < variation x I k)
    (hc : ∀ l ∈ J, circleDist (dot k (x l)) ≤ ε) :
    Packed x B J 1 ε (n+1) := by
  exact h.binary_peak hn he hs hb (peak_of_variation hv he he' hw) hc

lemma Packed.scaled {R H : ℕ} (h : Packed x B I m ((1/2:ℝ)^H) n)
    (hn : n < R) (hm : 0 < m) (he : 2*((R:ℝ)*m*(1/2:ℝ)^H) ≤ ε)
    (hs : J ⊆ I) (hb : ∀ i, |(k i:ℝ)| ≤ B) (hj : j ∈ I)
    (hw : ε ≤ circleDist (dot k (x j))) (hu : (m:ℝ)*circleDist (dot k (x j)) < 1/2)
    (hc : ∀ l ∈ J, circleDist (dot k (x l)) ≤ (1/2:ℝ)^H) :
    Packed x B J m ((1/2:ℝ)^H) (n+1) := by
  refine h.advance hs hb hj ?_ hc
  intro a ha hh
  apply lt_of_lt_of_le _ (he.trans (hw.trans (small_multiple ha (by exact_mod_cast hh) hu)))
  gcongr

end
end TwoPrimeWindows.Returns
