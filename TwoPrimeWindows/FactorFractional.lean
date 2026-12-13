module
public import TwoPrimeWindows.FactorRounding

/-!
# Rounding two sums with a constant error in cardinality

Move along a dependence of three columns until one coefficient is
zero or one. This preserves both weighted sums without increasing
the total coefficient. Only the last two positions are rounded up.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

namespace Fractional

variable {U : Finset ℕ} {f g p d : ℕ → ℝ}

lemma three {x y z u v w : ℝ} (hx : 0 < x) :
    ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ a*x+b*y+c*z = 0 ∧ a*u+b*v+c*w = 0 := by
  by_cases h : x*v-y*u = 0
  · exact ⟨y,-x,0,.inr (.inl (neg_ne_zero.mpr hx.ne')),by ring,by linarith only [h]⟩
  exact ⟨y*w-z*v,z*u-x*w,x*v-y*u,.inr (.inr h),by ring,by ring⟩

def delta (i : ℕ) (a : ℝ) (j : ℕ) := if j=i then a else 0

lemma one_sum {i : ℕ} (hi : i ∈ U) (a : ℝ) (f : ℕ → ℝ) :
    ∑ j ∈ U, delta i a j * f j = a*f i := by
  simp [delta,ite_mul,hi]

lemma dependence (hu : 2 < U.card) (hf : ∀ i ∈ U, 0 < f i) (g : ℕ → ℝ) :
    ∃ d : ℕ → ℝ, (∃ i ∈ U, d i ≠ 0) ∧
      (∑ i ∈ U, d i*f i) = 0 ∧ (∑ i ∈ U, d i*g i) = 0 := by
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := two_lt_card_iff.mp hu
  obtain ⟨a,b,c,hn,ha,hb⟩ := three (y:=f j) (z:=f k) (u:=g i) (v:=g j) (w:=g k) (hf i hi)
  refine ⟨fun m => delta i a m + delta j b m + delta k c m,?_,?_,?_⟩
  · rcases hn with h|h|h
    · exact ⟨i,hi,by simp [delta,hij,hik,h]⟩
    · exact ⟨j,hj,by simp [delta,hij.symm,hjk,h]⟩
    · exact ⟨k,hk,by simp [delta,hik.symm,hjk.symm,h]⟩
  · simp only [add_mul,sum_add_distrib,one_sum hi,one_sum hj,one_sum hk,ha]
  · simp only [add_mul,sum_add_distrib,one_sum hi,one_sum hj,one_sum hk,hb]

lemma direction (hu : 2 < U.card) (hf : ∀ i ∈ U, 0 < f i) (g : ℕ → ℝ) :
    ∃ d : ℕ → ℝ, (∃ i ∈ U, d i ≠ 0) ∧ (∑ i ∈ U, d i) ≤ 0 ∧
      (∑ i ∈ U, d i*f i) = 0 ∧ (∑ i ∈ U, d i*g i) = 0 := by
  obtain ⟨d,hn,ha,hb⟩ := dependence hu hf g
  rcases le_total (∑ i ∈ U, d i) 0 with h|h
  · exact ⟨d,hn,h,ha,hb⟩
  obtain ⟨i,hi,hne⟩ := hn
  exact ⟨fun j => -d j,⟨i,hi,neg_ne_zero.mpr hne⟩,by simpa using h,
    by simp [neg_mul,ha],by simp [neg_mul,hb]⟩

def room (p d : ℝ) := if 0 < d then (1-p)/d else p/(-d)

lemma room_nonneg {x a : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : 0 ≤ room x a := by
  unfold room
  split
  next h => exact div_nonneg (sub_nonneg.mpr hx.2) h.le
  next h => exact div_nonneg hx.1 (neg_nonneg.mpr (le_of_not_gt h))

lemma move {x a t : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (ht : 0 ≤ t) (ha : a ≠ 0)
    (he : t ≤ room x a) : x+t*a ∈ Set.Icc (0:ℝ) 1 := by
  unfold room at he
  split at he
  next h =>
    exact ⟨add_nonneg hx.1 (mul_nonneg ht h.le),by linarith only [(le_div_iff₀ h).mp he]⟩
  next h =>
    have hm := lt_of_le_of_ne (le_of_not_gt h) ha
    exact ⟨by linarith only [(le_div_iff₀ (neg_pos.mpr hm)).mp he],
      by linarith only [hx.2,mul_nonpos_of_nonneg_of_nonpos ht hm.le]⟩

lemma boundary {x a : ℝ} (ha : a ≠ 0) :
    x + room x a*a = 0 ∨ x + room x a*a = 1 := by
  unfold room
  split
  · right
    rw [div_mul_cancel₀ _ ha]
    ring
  left
  rw [div_neg,neg_mul,div_mul_cancel₀ _ ha,add_neg_cancel]

lemma slide (hp : ∀ i ∈ U, p i ∈ Set.Icc (0:ℝ) 1) (hn : ∃ i ∈ U, d i ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ (∀ i ∈ U, p i+t*d i ∈ Set.Icc (0:ℝ) 1) ∧
      ∃ i ∈ U, p i+t*d i = 0 ∨ p i+t*d i = 1 := by
  let S := U.filter (fun i => d i ≠ 0)
  obtain ⟨i,hi,hd⟩ := hn
  have hs : S.Nonempty := ⟨i,mem_filter.mpr ⟨hi,hd⟩⟩
  obtain ⟨j,hj,hmin⟩ := S.exists_min_image (fun m => room (p m) (d m)) hs
  obtain ⟨hju,hjd⟩ := mem_filter.mp hj
  have ht : 0 ≤ room (p j) (d j) := room_nonneg (hp j hju)
  refine ⟨_,ht,?_,j,hju,boundary hjd⟩
  intro k hk
  by_cases h : d k = 0
  · simpa [h] using hp k hk
  exact move (hp k hk) ht h (hmin _ (mem_filter.mpr ⟨hk,h⟩))

lemma invariant {t : ℝ} (h : ∑ i ∈ U, d i*f i = 0) (p : ℕ → ℝ) :
    ∑ i ∈ U, (p i+t*d i)*f i = ∑ i ∈ U, p i*f i := by
  simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum,h,mul_zero,add_zero]

/-- Round a point of a box to a subset. Both totals can only increase.
The loss is independent of the number of distinct ratios g i / f i. -/
theorem two (hf : ∀ i ∈ U, 0 < f i) (hg : ∀ i ∈ U, 0 ≤ g i)
    (hp : ∀ i ∈ U, p i ∈ Set.Icc (0:ℝ) 1) :
    ∃ D ⊆ U, (D.card:ℝ) ≤ (∑ i ∈ U, p i) + 2 ∧
      (∑ i ∈ U, p i*f i) ≤ ∑ i ∈ D, f i ∧ (∑ i ∈ U, p i*g i) ≤ ∑ i ∈ D, g i := by
  induction U using Finset.strongInductionOn generalizing p with
  | _ U ih =>
    rcases le_or_gt U.card 2 with h|h
    · refine ⟨U,subset_rfl,?_,?_,?_⟩
      · have hc : (U.card:ℝ) ≤ 2 := by exact_mod_cast h
        exact hc.trans (le_add_of_nonneg_left (sum_nonneg fun i hi => (hp i hi).1))
      · exact sum_le_sum fun i hi => mul_le_of_le_one_left (hf i hi).le (hp i hi).2
      · exact sum_le_sum fun i hi => mul_le_of_le_one_left (hg i hi) (hp i hi).2
    obtain ⟨d,hd,hs,ha,hb⟩ := direction h hf g
    obtain ⟨t,ht,hq,j,hj,he⟩ := slide hp hd
    let q := fun i => p i + t*d i
    have hc : ∑ i ∈ U, q i ≤ ∑ i ∈ U, p i := by
      unfold q
      rw [sum_add_distrib,← mul_sum]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht hs)
    have h₁ : (∑ i ∈ U.erase j, q i) + q j ≤ ∑ i ∈ U, p i :=
      le_trans (sum_erase_add _ _ hj).le hc
    have h₂ : (∑ i ∈ U.erase j, q i*f i) + q j*f j = ∑ i ∈ U, p i*f i :=
      (sum_erase_add U (fun i => q i*f i) hj).trans (invariant ha p)
    have h₃ : (∑ i ∈ U.erase j, q i*g i) + q j*g j = ∑ i ∈ U, p i*g i :=
      (sum_erase_add U (fun i => q i*g i) hj).trans (invariant hb p)
    obtain ⟨D,hd,hc',ha',hb'⟩ := ih (U.erase j) (erase_ssubset hj) (p:=q)
      (fun i hi => hf i (mem_erase.mp hi).2)
      (fun i hi => hg i (mem_erase.mp hi).2) (fun i hi => hq i (mem_erase.mp hi).2)
    have hu := hd.trans (erase_subset ..)
    change q j = 0 ∨ q j = 1 at he
    rcases he with he|he
    · rw [he] at h₁ h₂ h₃
      exact ⟨D,hu,by linarith only [hc',h₁],by linarith only [ha',h₂],by linarith only [hb',h₃]⟩
    have hj' : j ∉ D := fun hh => (mem_erase.mp (hd hh)).1 rfl
    rw [he] at h₁ h₂ h₃
    refine ⟨insert j D,insert_subset hj hu,?_,?_,?_⟩
    · rw [card_insert_of_notMem hj',Nat.cast_add,Nat.cast_one]
      linarith only [hc',h₁]
    · rw [sum_insert hj']
      linarith only [ha',h₂]
    · rw [sum_insert hj']
      linarith only [hb',h₃]

end Fractional

namespace Weights

variable {b : ℕ} {ρ C : ℝ} (w : Weights b)

lemma round_two (hp : Rate w.a ρ C) (m : ℕ) : ∃ D, w.Rounded ρ (w.before m) D 2 := by
  have hf : ∀ i ∈ w.before m, 0 < w.value i := by
    intro i hi
    have hh : 1 ≤ w.nextWeight i := (w.mem_marks.mp (w.before_mark hi)).2
    rw [w.grows (w.mem_openSlots.mp (w.before_open _ hi)).2] at hh
    exact pos_of_mul_pos_right (zero_lt_one.trans_le hh) (Nat.cast_nonneg _)
  obtain ⟨D,hd,hc,hm,hn⟩ := Fractional.two (g:=w.nextWeight)
    (p:=fun i => share ρ (w.a i)) hf (fun _ _ => w.nonneg _)
    (fun _ _ => ⟨share_nonneg hp.one _,share_le hp.two (w.lo _)⟩)
  exact ⟨D,hd,by simpa using hc,hm,hn⟩

end Weights

end Factor.Scalar

end
end TwoPrimeWindows.Returns
