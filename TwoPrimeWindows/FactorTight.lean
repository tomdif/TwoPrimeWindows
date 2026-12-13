module
public import TwoPrimeWindows.FactorFractional
public import TwoPrimeWindows.FactorUpper

/-!
# Charging a run of consecutive marks only once per position

An isolated mark has a stronger lower bound than a general mark.
A mark followed by another needs no extra position for its successor.
Both savings survive the rounding of the fractional selection.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

namespace Weights

variable {b m j : ℕ} {ρ C : ℝ}
variable (w : Weights b)

/-- If a mark has no successor mark, then it is large enough even
after the change of scale. -/
def Separated : Prop :=
  ∀ j, 1 ≤ w.value j → w.value (j+1) < 1 → 1 ≤ discount b*w.value j

def fee (j : ℕ) : ℝ := if w.value (j+1) < 1 then 2 else 1

lemma initial_fee (m : ℕ) : ((w.initial m).card:ℝ) ≤ (∑ j ∈ w.marks m, w.fee j) + 2 := by
  let E := w.marks m
  let I := E.filter fun i => w.value (i+1) < 1
  have hs : w.initial m ⊆ insert m (insert 0 (E ∪ I.image (fun j => j+1))) := by
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact mem_insert_self ..
    rcases mem_insert.mp hi with rfl|hi
    · exact mem_insert_of_mem (mem_insert_self ..)
    rcases mem_union.mp hi with hi|hi
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ hi))
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have hh := (w.mem_marks.mp hj).1
    by_cases ht : j+1 = m
    · exact mem_insert.mpr (Or.inl ht)
    apply mem_insert_of_mem
    apply mem_insert_of_mem
    rcases lt_or_ge (w.value (j+1)) 1 with h|h
    · exact mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,h⟩,rfl⟩)
    exact mem_union_left _ (w.mem_marks.mpr ⟨by omega,h⟩)
  have h : (w.initial m).card ≤ E.card+I.card+2 := by
    have hh := (card_le_card hs).trans ((card_insert_le ..).trans
      (Nat.add_le_add_right ((card_insert_le ..).trans
        (Nat.add_le_add_right ((card_union_le ..).trans
          (Nat.add_le_add_left card_image_le E.card)) _)) _))
    omega
  have he (j : ℕ) : w.fee j = 1 + (if w.value (j+1)<1 then (1:ℝ) else 0) := by
    unfold fee
    split <;> norm_num
  simp only [he,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_boole]
  exact_mod_cast h

lemma mask_fee (m : ℕ) (D : Finset ℕ) :
    ((w.mask m D).card:ℝ) ≤ (∑ j ∈ w.marks m, w.fee j) + D.card + 3 := by
  have hx := (card_union_le (w.initial m) (D ∪ w.last m)).trans
    (Nat.add_le_add_left ((card_union_le ..).trans (Nat.add_le_add_left (w.last_count _) _)) _)
  have he : ((w.mask m D).card:ℝ) ≤ ((w.initial m).card:ℝ) + (D.card+1:ℝ) :=
    by exact_mod_cast hx
  linarith only [he,w.initial_fee m]

lemma support (hb : 5 ≤ b) (hs : w.Separated) (hm : 1 ≤ w.value j)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    w.fee j + t ≤ discount b * ((2+t)*w.value j) := by
  rw [fee,mul_left_comm]
  split
  next h => exact le_mul_of_one_le_right (by linarith) (hs _ hm h)
  have hh := le_trans (discount_lo hb) (le_mul_of_one_le_right
    (by linarith only [discount_lo hb] : 0 ≤ discount b) hm)
  linarith only [mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ 2+t),ht']

lemma fee_le (hb : 5 ≤ b) (hs : w.Separated) (r : Rate w.a ρ C)
    (hj : j ∈ w.marks m) : w.fee j ≤ discount b*C*w.value j := by
  have hm := (w.mem_marks.mp hj).2
  have hh := w.support hb hs hm (t:=0) le_rfl zero_le_one
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right r.low
    (w.nonneg j)) (by linarith only [discount_lo hb] : 0 ≤ discount b)
  linarith only [hh,he]

lemma share_fee (hb : 5 ≤ b) (hs : w.Separated) (r : Rate w.a ρ C)
    (hj : j ∈ w.before m) :
    share ρ (w.a j) ≤ (discount b*C*w.value (j+1)-w.fee (j+1)) +
      discount b*C*(share ρ (w.a j)*w.value j) := by
  have h := w.support hb hs (w.mem_marks.mp (w.before_mark hj)).2
    (share_nonneg r.one _) (share_le r.two (w.lo j))
  have he : (2 + share ρ (w.a j))*w.value (j+1) ≤
      C*(w.value (j+1)+share ρ (w.a j)*w.value j) := by
    rw [show w.value (j+1) = w.a j*w.value j from w.grows (w.mem_openSlots.mp
      (w.before_open m hj)).2]
    linarith only [mul_le_mul_of_nonneg_right (r.charge j) (w.nonneg j)]
  linarith only [h,mul_le_mul_of_nonneg_left he
    (by linarith only [discount_lo hb] : 0 ≤ discount b)]

lemma discounted (hb : 5 ≤ b) (hs : w.Separated) (r : Rate w.a ρ C) (m : ℕ) :
    (∑ i ∈ w.marks m, w.fee i) + (∑ j ∈ w.before m, share ρ (w.a j))
      ≤ discount b*C*w.potential ρ m := by
  have hi : Set.InjOn (fun i : ℕ => i+1) ↑(w.before m) :=
    fun _ _ _ _ h => Nat.add_right_cancel h
  have he := sum_le_sum_of_subset_of_nonneg (w.before_image m)
    (f:=fun i => discount b*C*w.value i - w.fee i)
    (fun i hh _ => sub_nonneg.mpr (w.fee_le hb hs r hh))
  rw [sum_image hi] at he
  have hh := sum_le_sum (s:=w.before m) fun _ hj => w.share_fee hb hs r hj
  rw [sum_add_distrib] at hh
  have ht := hh.trans (add_le_add_left he _)
  rw [sum_sub_distrib,← mul_sum,← mul_sum] at ht
  unfold potential
  linarith only [ht]

theorem tight_mask {τ : ℝ} (hb : 5 ≤ b) (hs : w.Separated) (r : Rate w.a ρ C)
    (n : ℕ) (hτ : 10 ≤ τ) :
    ∃ P ⊆ range n, (P.card:ℝ) ≤ discount b*C*τ + 10 ∧
      ∀ v ≤ n, w.light v P τ ∨ w.heavy v P τ := by
  have hC : 0 < C := by linarith only [r.low]
  have hD : 0 < discount b := by linarith only [discount_lo hb]
  have ht : 0 < τ := by linarith only [hτ]
  apply w.prefix_mask_by (ρ:=ρ) (by positivity) n hτ
  intro m hm
  obtain ⟨D,hd⟩ := w.round_two r m
  obtain ⟨P,hp,hc,hl,he⟩ := w.after_rounding r hτ hm hd
  refine ⟨P,hp,?_,hl,he⟩
  have hh : (P.card:ℝ) ≤ ((w.mask m D).card:ℝ)+5 := by exact_mod_cast hc
  have h₁ := hd.cost
  push_cast at h₁
  linarith only [hh,w.mask_fee m D,h₁,w.discounted hb hs r m,
    mul_le_mul_of_nonneg_left hm (mul_pos hD hC).le]

end Weights

variable {b : ℕ} {ρ C : ℝ} {x : ℕ → Fin 1 → ℝ}

theorem tight_upper (hb : 5 ≤ b) (o : Orbit x b) (r : Weights.Rate o.scale ρ C) :
    ∃ P : Finset ℕ, (P.card:ℝ) ≤ C*((b:ℝ)^2/3)+11 ∧ ∀ n, Robust x b n P := by
  have hs : (weights o).Separated := fun _ => isolated o hb
  have ht (n : ℕ) := (weights o).tight_mask hb hs r n (target_size hb).1
  have hC : 0 < C := by linarith only [r.low]
  have hD : 0 < discount b := by linarith only [discount_lo hb]
  have hz := scale_pos hb
  obtain ⟨P,hp,he⟩ := from_masks o (by positivity) ht
  refine ⟨P,?_,he⟩
  linarith only [hp,r.high,congrArg (C * ·) (discount_mul hb)]

end Factor.Scalar

end
end TwoPrimeWindows.Returns
