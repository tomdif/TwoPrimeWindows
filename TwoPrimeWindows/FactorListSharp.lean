module
public import TwoPrimeWindows.FactorListBound
public import TwoPrimeWindows.FactorDecoding

/-!
# Sharpness of the list bound for integer observations

For every b at least 5000 there are 66 different diagonal coefficients
compatible with one and the same pair of integer observations in the
two proved intervals. Each candidate is realized by two multipliers.
This concerns interval information, without a claim of equality of
the exact optima for these sets.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

namespace Price

variable {b m s w n : ℕ}

lemma align (b : ℕ) : ∃ w n : ℕ, 5 ≤ w ∧ w ≤ 7 ∧ 2*b^2+b+w = 3*n+2 := by
  let N := 2*b^2+b
  let n := (N+5)/3
  exact ⟨3*n+2-N,n,by unfold n N; omega⟩

lemma shifted (hm : 4928 ≤ m) (hs : 5 ≤ s) (ht : s ≤ 72) :
    (m:ℝ)+2*s-2 ≤ diagonal m*((m:ℝ)+s)^2 ∧
    diagonal m*((m:ℝ)+s)^2 ≤ (m:ℝ)+2*s-1 := by
  have hh : (4928:ℝ) ≤ m := by exact_mod_cast hm
  have ha : (5:ℝ) ≤ s := by exact_mod_cast hs
  have hb : (s:ℝ) ≤ 72 := by exact_mod_cast ht
  have hn : (0:ℝ) < m := by linarith only [hh]
  have hl : 2*(s:ℝ) ≤ ((s:ℝ)-4)*m := by
    linarith only [mul_le_mul_of_nonneg_right ha hn.le,hb,hh]
  have hu : (s:ℝ)*(s-4:ℝ) ≤ m := by
    nlinarith only [hb,ha,hh]
  unfold diagonal
  constructor
  · field_simp
    linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg s)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hu hn.le,sq_nonneg (s:ℝ)]

lemma shifted_prefix (hm : 4928 ≤ m) (hw : 5 ≤ w) (hw' : w ≤ 7)
    (hs : w ≤ s) (ht : s ≤ w+65) (hb : b = m+s)
    (he : 2*b^2+b+w = 3*n+2) :
    Fits b 11 ((n:ℝ)+11) (m,m) := by
  have hc : center b (m,m) = (2*(b:ℝ)^2+diagonal m*(b:ℝ)^2)/3 := by
    have h := diagonal_eq (show 2 ≤ m by omega)
    simp only [value] at h
    simp only [center]
    rw [← h]
    ring
  have hd : 2*(b:ℝ)^2+b+w = 3*n+2 := by exact_mod_cast he
  have h₁ : (w:ℝ) ≤ s := by exact_mod_cast hs
  have h₂ : (s:ℝ) ≤ w+65 := by exact_mod_cast ht
  have h₃ : (b:ℝ) = m+s := by exact_mod_cast hb
  have hh := shifted hm (show 5 ≤ s by omega) (by omega)
  rw [← h₃] at hh
  rw [Fits,hc,abs_le]
  constructor <;> linarith only [hh.1,hh.2,hd,h₁,h₂,h₃]

lemma shifted_fixed (hm : 4928 ≤ m) (hb : b ≤ m+72) (ht : 5 ≤ b) :
    FixedFits b ⌈2*baseline b⌉₊ (m,m) := by
  have hh : (4928:ℝ) ≤ m := by exact_mod_cast hm
  have he : (b:ℝ) ≤ m+72 := by exact_mod_cast hb
  have hp : (0:ℝ) < m-1 := by linarith only [hh]
  have hr : (ratio m-1)*b/3 ≤ 1 := by
    unfold ratio
    field_simp
    linarith only [he,hh]
  have hu := Nat.ceil_lt_add_one (show 0 ≤ 2*baseline b by linarith only [base_nonneg ht])
  have hl := fixedCenter_floor (b:=b) (l:=m) (by omega)
  simp only [FixedFits,fixedCenter]
  unfold fixedCenter at hl
  constructor <;> linarith only [hr,hl,hu,Nat.le_ceil (2*baseline b)]

/-- The lower test for list size uses a block of 66 successive minima.
The shift w places an integer in the common prefix interval. -/
theorem sharp_66 (hb : 5000 ≤ b) :
    ∃ X Y : ℕ, ∃ P : Finset Entry, P.card = 66 ∧
      ∀ p ∈ P, Alphabet (support p b) p.1 p.2 b ∧
        FixedFits b X p ∧ Fits b 11 Y p := by
  obtain ⟨w,n,hw,hw',he⟩ := align b
  let f := fun i : ℕ => (b-(w+i),b-(w+i))
  refine ⟨⌈2*baseline b⌉₊,n+11,(range 66).image f,?_,?_⟩
  · rw [card_image_of_injOn,card_range]
    intro i hi j hj hij
    have h : b-(w+i) = b-(w+j) := congrArg Prod.fst hij
    have := mem_range.mp hi
    have := mem_range.mp hj
    omega
  intro p hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  have := mem_range.mp hi
  let m := b-(w+i)
  have hm : 4928 ≤ m := by unfold m; omega
  have ht : b = m+(w+i) := by unfold m; omega
  change Alphabet (support (m,m) b) m m b ∧ FixedFits b _ (m,m) ∧ Fits b 11 _ (m,m)
  refine ⟨realizes (p:=(m,m)) (admitted_diagonal (by omega)) (by omega)
    (by change m ≤ b; omega),shifted_fixed hm (by omega) (by omega),?_⟩
  rw [Nat.cast_add,Nat.cast_ofNat]
  exact shifted_prefix hm hw hw' (by omega) (by omega) ht he

/-- In particular even exact equality of prefix budgets can come
from at most this many different pairs. The rules can vary. -/
theorem common_budget {P : Finset Entry} (hb : 5 ≤ b) (N : ℕ)
    (hs : ∀ p ∈ P, ∃ A R, Alphabet A p.1 p.2 b ∧ H R A b = N) :
    P.card ≤ 66 := by
  apply at_most_66 (b:=b) (x:=(N:ℝ))
  intro p hp
  obtain ⟨A,R,ha,he⟩ := hs p hp
  exact ⟨admitted hb ha,(ha.bounds _ ha.best).2,by rw [← he]; exact prefix_eleven R hb ha⟩

end Price

end Factor.Scalar

end
end TwoPrimeWindows.Returns
