module
public import TwoPrimeWindows.FactorNearest
public import TwoPrimeWindows.FactorWindow

/-!
# Uniform precision for the prefix cost

Taking the two prefix counts together gives a bound of eleven
positions on either side, independent of the multipliers.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

namespace Cycle

variable (c : Cycle)

variable {n : ℕ} {P : Finset ℕ}

lemma D_price (hh : 3 ≤ c.h) :
    3*c.D^2 + 4*c.b/3 - 2 ≤ (4*c.b/3+17/15)*c.D := by
  have ha := sub_nonneg.mpr c.D_lo
  have hb := c.D_hi hh
  linarith only [mul_nonneg ha (sub_nonneg.mpr hb),
    mul_nonneg ha (sub_nonneg.mpr c.blo),hb]

lemma price_estimate :
    rate c.l c.h*c.targetSize ≤ 3*c.targetSize-8*c.b/3-22/5 + 11 := by
  have ht : 0 ≤ c.targetSize := by unfold targetSize; positivity
  have he := mul_le_mul_of_nonneg_right c.rate_bound ht
  unfold targetSize at he ⊢
  linarith only [he,sq_nonneg (13*(c.b:ℝ)-64)]

lemma two_counts {k : ℕ} (hh : 3 ≤ c.h)
    (hn : c.targetSize-6/5-c.D ≤ n*c.D)
    (hk : c.targetSize-2*c.b/3-1/5-c.D ≤ k*c.D)
    (hp : 2*(k:ℝ) - ((c.b:ℝ)-1)/3 ≤ c.high P)
    (hq : (3*c.D-2)*n - 3*((c.b:ℝ)/3) ≤ c.low P) :
    rate c.l c.h*c.targetSize ≤ P.card+11 := by
  have hd := zero_lt_one.trans_le c.D_lo
  have hs : 3*c.targetSize-8*c.b/3-22/5 ≤ P.card := by
    apply le_of_mul_le_mul_right _ hd
    rw [← c.split_count P]
    linarith only [mul_le_mul_of_nonneg_left hn (by linarith only [c.D_lo] : 0 ≤ 3*c.D-2),
      hk,mul_le_mul_of_nonneg_right (add_le_add hp hq) hd.le,c.D_price hh]
  linarith only [hs,c.price_estimate]

lemma two_prefixes (hl : c.b^2 ≤ c.l^c.L) (hh : 3 ≤ c.h)
    (hc : ∀ k ≤ c.b^2, Endpoints c.x (k*c.N) P)
    (hn : c.targetSize-6/5-c.D ≤ n*c.D) (he : c.smallLoss n P < c.b/3) :
    rate c.l c.h*c.targetSize ≤ P.card+11 := by
  obtain ⟨k,hk,ht,_,hg⟩ := c.frontier hl hh c.slack_nonneg c.slack_budget P
  have ha := c.past hl hh c.slack_nonneg hg
  unfold slack at ha
  exact c.two_counts hh hn (by linarith only [ha,(c.small_error hl hh).2])
    (c.upward (hc _ hk) ht) (c.short_cost hh he)

theorem precise_lower (hl : c.b^2 ≤ c.l^c.L) (hh : 3 ≤ c.h)
    (hc : ∀ n ≤ c.b^2, Endpoints c.x (n*c.N) P) :
    rate c.l c.h*((c.b:ℝ)^2/3) ≤ (P.card:ℝ)+11 := by
  obtain ⟨n,hn,hs,_,ht⟩ := c.frontier hl hh zero_le_one
    (by linarith only [c.budget_pos,c.blo]) P
  change rate c.l c.h*c.targetSize ≤ (P.card:ℝ)+11
  rcases lt_or_ge (c.leave n P) c.K with he|he
  · rcases hn.eq_or_lt with rfl|hn
    · have h := c.high_forced he
      push_cast at h
      unfold targetSize
      linarith only [h,c.split_count P,c.low_nonneg P,
        mul_le_mul_of_nonneg_right c.rate_bound (sq_nonneg (c.b:ℝ)),sq_nonneg ((c.b:ℝ)-1)]
    linarith only [c.ample hl hh hn he (ht.resolve_left hn.ne)]
  apply c.two_prefixes hl hh hc _ (c.nearest (hc _ hn) hs he)
  linarith only [c.past hl hh zero_le_one ht,(c.small_error hl hh).2,c.eta_pos]

end Cycle

variable {A A' : Finset ℕ} {l h b : ℕ}

theorem precise_test (hb : 5 ≤ b) (s : Alphabet A l h b) :
    ∃ (x : ℕ → Fin 1 → ℝ) (o : Orbit x b), (∀ j, o.scale j ∈ A) ∧
      ∀ P, (∀ n ≤ b^2, Endpoints x (n*periodLength l b) P) →
        rate l h*((b:ℝ)^2/3) ≤ (P.card:ℝ)+11 := by
  let c : Cycle := ⟨l,h,b,2*Nat.clog l b,s.lo,(s.bounds h s.best).1,(s.bounds h s.best).2,hb⟩
  have he : c.b^2 ≤ c.l^c.L := by
    change b^2 ≤ l^(2*Nat.clog l b)
    rw [mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog s.lo b) _
  exact ⟨c.x,c.orbit,c.allowed s.least s.best s.greatest,
    fun _ hc => c.precise_lower he (s.three hb) hc⟩

open scoped Classical
variable (R S : Rule)

theorem prefix_eleven (hb : 5 ≤ b) (s : Alphabet A l h b) :
    |(H R A b:ℝ) - rate l h*((b:ℝ)^2/3)| ≤ 11 := by
  refine abs_le.mpr ⟨?_,by linarith only [(prefix_window R hb s).2]⟩
  obtain ⟨x,o,hx,ht⟩ := precise_test hb s
  have hs : Prefix R A b (H R A b) := Nat.find_spec (prefix_exists R A b)
  obtain ⟨P,hp,hh⟩ := hs x o hx
  have hp' : (P.card:ℝ) ≤ H R A b := by exact_mod_cast hp
  linarith only [ht P (fun n _ => works_endpoints R (hh _)),hp']

theorem same_three (hb : 5 ≤ b) (s : Alphabet A l h b) (s' : Alphabet A' l h b) :
    H R A b ≤ H S A' b + 22 := by
  have hh : (H R A b:ℝ) ≤ H S A' b + (22:ℝ) := by
    linarith only [(abs_le.mp (prefix_eleven R hb s)).2,(abs_le.mp (prefix_eleven S hb s')).1]
  exact_mod_cast hh

theorem three_steps_precise (hb : 5 ≤ b) (s : Alphabet A l h b) :
    H .modular A b ≤ H .endpoints {l,h,b} b + 22 :=
  same_three .modular .endpoints hb s s.reduce

end Factor.Scalar

end
end TwoPrimeWindows.Returns
