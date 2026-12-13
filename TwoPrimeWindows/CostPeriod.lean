module
public import TwoPrimeWindows.CostCuts

/-!
# Local packing between two cuts

Only the coordinates after the first cut are charged. We use either
one whole period at the second cut or a shorter interval ending before
the next test, so the same estimate controls intermediate scales.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Cost

open Finset
open scoped Classical

variable {Q : Set ℕ} {s c q p A X h : ℕ} {a : ℤ} {T : Finset ℕ}

lemma count_split (ha : A ≤ X) :
    (late Q A X).card + count Q A = count Q X := by
  have h : through Q A ⊆ through Q X := by
    intro p hp
    exact mem_through.mpr ⟨(mem_through.mp hp).1,(mem_through.mp hp).2.trans ha⟩
  exact card_sdiff_add_card_eq_card h

lemma short_loss (ha : 0 < A) (hh : 0 < h) (ht : ∀ q ∈ T, A < q)
    (he : h*c*T.card ≤ A) : loss c T ≤ 1/(h:ℚ) := by
  calc
    _ ≤ ∑ _q ∈ T, (c:ℚ)/A := by
      apply sum_le_sum
      intro q hq
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by exact_mod_cast (ht q hq).le)
    _ = T.card*((c:ℚ)/A) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      have he' : (h:ℚ)*c*T.card ≤ A := by exact_mod_cast he
      field_simp
      linarith only [he']

lemma local_selection (hs : 2 ≤ s) (ha : 0 < A) (hc : c ≤ A)
    (hh : 2 ≤ h) (ht : ∀ q ∈ T, A < q) (he : h*c*T.card ≤ A)
    (H : Finset ℤ) :
    ∃ B ⊆ H, (h-1)*H.card ≤ h*s^T.card*B.card ∧ ∀ q ∈ T, Close s c q B := by
  obtain ⟨B,hB,hb,hq⟩ := ordinary_selection hs (fun q hq => hc.trans_lt (ht q hq)) H
  refine ⟨B,hB,?_,hq⟩
  have hp : 0 < h := by omega
  have h₁ := short_loss ha hp ht he
  have h₂ : (H.card:ℚ)*(1-1/(h:ℚ)) ≤ (s:ℚ)^T.card*B.card :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left h₁ 1) (by positivity)).trans hb
  have h₃ : (((h-1 : ℕ) : ℚ))*H.card ≤ (h:ℚ)*s^T.card*B.card := by
    rw [Nat.cast_sub hp,Nat.cast_one]
    field_simp at h₂
    linarith only [h₂]
  exact_mod_cast h₃

/-- Multiples of A in the whole period of length p. -/
def period (A p : ℕ) : Finset ℤ :=
  (range (p/A)).image fun i : ℕ => (A:ℤ)*i

lemma period_size (ha : 0 < A) (hd : A ∣ p) :
    A*(period A p).card = p := by
  unfold period
  rw [card_image_of_injOn,card_range,Nat.mul_div_cancel' hd]
  intro x _ y _ he
  exact_mod_cast mul_left_cancel₀ (show (A:ℤ) ≠ 0 by omega) he

lemma in_period {z : ℤ} (hz : z ∈ period A p) :
    (A:ℤ) ∣ z ∧ 0 ≤ z ∧ z < p := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  have hlt := mem_range.mp hi
  have hp : 0 < A := Nat.pos_of_ne_zero (by intro e; rw [e,Nat.div_zero] at hlt; omega)
  have hh := Nat.mul_lt_mul_of_pos_left hlt hp
  exact ⟨dvd_mul_right _ _,by positivity,by
    exact_mod_cast hh.trans_le (Nat.mul_div_le p A)⟩

lemma same_period {x y : ℤ} (hx : x ∈ period A p) (hy : y ∈ period A p)
    (h : (p:ℤ) ∣ x-y) : x=y := by
  have := in_period hx
  have := in_period hy
  by_contra hn
  have := Int.natAbs_le_of_dvd_ne_zero h (sub_ne_zero.mpr hn)
  omega

lemma Base.local_pack (ha : Base s Q a A A) (hs : 2 ≤ s)
    (hp : Cut Q p) (hd : A ∣ p) (hl : A < p)
    {B : Finset ℤ} (hB : B ⊆ period A p)
    (ht : ∀ q ∈ (late Q A p).erase p, Close s (s*a.natAbs) q B) :
    B.card ≤ s-1 := by
  have hsep : Separated s p B := by
    intro x hx y hy
    apply ha.of_prefix hl (fun _ => ha.at_cut hp hd) _
      (dvd_sub (in_period (hB hx)).1 (in_period (hB hy)).1)
    intro q hq hq' hq'' hn
    exact ht q (mem_erase.mpr ⟨hn,mem_late.mpr ⟨hq,hq',hq''⟩⟩) x hx y hy
  have hr := strict_packing hs (ha.positive p hp.1) hsep
  rw [card_image_of_injOn] at hr
  · omega
  · intro x hx y hy h
    exact same_period (hB hx) (hB hy) (Int.modEq_iff_dvd.mp (show y ≡ x [ZMOD (p:ℤ)] from h.symm))

end LocalTransfer.Dyadic.Profile.Cost
