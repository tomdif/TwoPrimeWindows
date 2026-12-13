module
public import TwoPrimeWindows.CostHarmonic

/-!
# Controlling small common divisors

Let M be divisible by all integers through Bc. Multiplication by any
i between one and B scales gcd(q,M) by exactly i when gcd(q,M) < c.
This gives a harmonic estimate uniform over finite sets of tests.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Cost

open Finset
open scoped Classical

variable {T : Finset ℕ} {B c d q i j M : ℕ}

def ContainsSmall (M B : ℕ) : Prop := ∀ i, 0 < i → i ≤ B → i ∣ M

lemma ContainsSmall.scale (h : ContainsSmall M (B*c)) (hq : 0 < q)
    (hg : Nat.gcd q M < c) (hi : i ∈ Ioc 0 B) :
    Nat.gcd (i*q) M = i*Nat.gcd q M := by
  apply Nat.dvd_antisymm
  · rw [← Nat.gcd_mul_left]
    exact Nat.gcd_dvd_gcd_of_dvd_right _ (dvd_mul_left _ _)
  · exact Nat.dvd_gcd (mul_dvd_mul_left i (Nat.gcd_dvd_left ..))
      (h _ (Nat.mul_pos (mem_Ioc.mp hi).1 (Nat.gcd_pos_of_pos_left _ hq))
        (Nat.mul_le_mul (mem_Ioc.mp hi).2 hg.le))

lemma ContainsSmall.image_bound (h : ContainsSmall M (B*c)) (hd : d < c)
    (ht : ∀ q ∈ T, 0 < q ∧ Nat.gcd q M = d) :
    harmonic B * loss 1 T ≤ harmonic (B*T.card) := by
  let U := Ioc 0 B ×ˢ T
  let f := fun z : ℕ × ℕ => z.1*z.2
  have hinj : Set.InjOn f (↑U) := by
    rintro ⟨i,q⟩ hi ⟨j,r⟩ hj he
    obtain ⟨hi,hq⟩ := mem_product.mp hi
    obtain ⟨hj,hr⟩ := mem_product.mp hj
    obtain ⟨hq',eq⟩ := ht q hq
    obtain ⟨hr',er⟩ := ht r hr
    change i*q = j*r at he
    have hi' := h.scale hq' (eq.trans_lt hd) hi
    have hj' := h.scale hr' (er.trans_lt hd) hj
    rw [he,hj',eq,er] at hi'
    have hp : 0 < d := eq ▸ Nat.gcd_pos_of_pos_left _ hq'
    have hij : i = j := Nat.eq_of_mul_eq_mul_right hp hi'.symm
    subst j
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (mem_Ioc.mp hi).1 he)
  have hs (k : ℕ) (hk : k ∈ U.image f) : 0 < k := by
    obtain ⟨⟨i,q⟩,he,rfl⟩ := mem_image.mp hk
    obtain ⟨hi,hq⟩ := mem_product.mp he
    exact Nat.mul_pos (mem_Ioc.mp hi).1 (ht q hq).1
  have hn := harmonic_bound hs
  rw [card_image_of_injOn hinj,show U.card = B*T.card by
    rw [show U = Ioc 0 B ×ˢ T from rfl,card_product,Nat.card_Ioc,Nat.sub_zero]] at hn
  apply le_trans (le_of_eq _) hn
  unfold harmonic loss
  rw [sum_image hinj,sum_mul]
  unfold U
  rw [sum_product]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  apply sum_congr rfl
  intro q hq
  simp [f,div_eq_mul_inv,mul_comm]

theorem ContainsSmall.harmonic_bound (h : ContainsSmall M (B*c))
    (ht : ∀ q ∈ T, 0 < q ∧ Nat.gcd q M < c) :
    harmonic B * loss 1 T ≤ (c:ℚ) * harmonic (B*T.card) := by
  let g := fun q => Nat.gcd q M
  have hm (q : ℕ) (hq : q ∈ T) : g q ∈ range c := mem_range.mpr (ht q hq).2
  unfold loss
  rw [← sum_fiberwise_of_maps_to hm, mul_sum]
  calc
    _ ≤ ∑ _d ∈ range c, harmonic (B*T.card) := by
      apply sum_le_sum
      intro d hd
      have hd' := mem_range.mp hd
      let U := T.filter fun q => g q = d
      have hu (q : ℕ) (hq : q ∈ U) : 0 < q ∧ Nat.gcd q M = d :=
        ⟨(ht q (mem_filter.mp hq).1).1,(mem_filter.mp hq).2⟩
      exact (h.image_bound hd' hu).trans (harmonic_mono
        (Nat.mul_le_mul_left B (card_le_card (filter_subset _ _))))
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

/-- The loss can be made as small a multiple of log(card T) as desired.
The same M applies for every cutoff and finite subset. -/
theorem ContainsSmall.log_loss {e n : ℕ}
    (h : ContainsSmall M (2^j*c)) (he : 8*e*c*c ≤ j)
    (ht : ∀ q ∈ T, 0 < q ∧ Nat.gcd q M < c) (hn : T.card ≤ 2^n) :
    4*(e:ℚ)*loss c T ≤ j+n+1 := by
  have h1 := h.harmonic_bound ht
  have hh : harmonic (2^j*T.card) ≤ (j:ℚ)+n+1 := by
    have ht' := harmonic_mono (Nat.mul_le_mul_left (2^j) hn)
    rw [← pow_add] at ht'
    simpa using ht'.trans (harmonic_pow _).2
  have h2 : (8:ℚ)*e*c*c ≤ j := by exact_mod_cast he
  have h3 : 4*(e:ℚ)*c*c ≤ harmonic (2^j) := by linarith only [h2,(harmonic_pow j).1]
  rcases eq_zero_or_pos c with rfl|hc
  · rw [loss_scale]
    simp
    positivity
  apply le_of_mul_le_mul_left _ (show 0 < (c:ℚ) by positivity)
  calc
    _ = 4*(e:ℚ)*c*c*loss 1 T := by rw [loss_scale c]; ring
    _ ≤ harmonic (2^j) * loss 1 T := mul_le_mul_of_nonneg_right h3 loss_nonneg
    _ ≤ _ := h1.trans (mul_le_mul_of_nonneg_left hh (by positivity))

end LocalTransfer.Dyadic.Profile.Cost
