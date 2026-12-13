module
public import TwoPrimeWindows.FactorPeriod

/-!
# Combining the two costs on either side of a crossing

An upper bound on the exterior forces enough selections in complete
periods. A large selected total one period later also forces enough
selections. A nonnegative linear combination recovers the coefficient
from the upper bound.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

variable {l h b : ℕ} {M Y J : ℝ}

lemma crossing_bound (hl : 2 ≤ l) (hh : 2 ≤ h)
    (h₁ : (3 + ratio l*(1/(h:ℝ)))*J - Y ≤ M)
    (h₂ : h*Y - ((h:ℝ)-2)*J ≤ M) :
    rate l h * Y ≤ M := by
  have hp : (2:ℝ) ≤ h := by exact_mod_cast hh
  have hn : (0:ℝ) < h := by linarith only [hp]
  have hr := zero_lt_one.trans_le (ratio_one hl)
  have hu : (3*h + ratio l)*J - h*Y ≤ h*M := by
    have he := mul_le_mul_of_nonneg_left h₁ hn.le
    field_simp at he
    linarith only [he]
  apply le_of_mul_le_mul_right _ (rate_den hl h)
  linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hp),
    mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 3*h + ratio l),
    congrArg (· * Y) (rate_eq hl h)]

namespace Cycle

variable (c : Cycle) {n : ℕ} {P : Finset ℕ}

lemma budget_pos : 0 ≤ c.K - c.b := by
  unfold K
  nlinarith only [c.blo,c.eta_le]

lemma rate_bound : rate c.l c.h ≤ 35/16 := rate_high c.lo (c.lo.trans c.mid)

lemma late (hs : c.take (c.b^2) P ≤ c.K-c.b)
    (ha : Endpoints c.x (c.b^2*c.N) P) :
    rate c.l c.h*((c.b:ℝ)^2/3) ≤ (P.card:ℝ)+4*c.b+8 := by
  have h := c.high_forced (c.necessary ha hs)
  push_cast at h
  linarith only [h,c.split_count P,c.low_nonneg P,c.bpos,
    mul_le_mul_of_nonneg_right c.rate_bound (sq_nonneg (c.b:ℝ)),sq_nonneg (c.b:ℝ)]

lemma eta_budget (hl : c.b^2 ≤ c.l^c.L) (hn : n ≤ c.b^2) : n*c.η ≤ 1/2 := by
  have h : (n:ℝ) ≤ (c.l:ℝ)^c.L := by exact_mod_cast hn.trans hl
  apply (mul_le_mul_of_nonneg_right h c.eta_pos.le).trans
  rw [c.top]
  exact one_div_le_one_div_of_le (by norm_num) c.hlo

lemma before_crossing (hl : c.b^2 ≤ c.l^c.L) (hn : n ≤ c.b^2) (he : c.leave n P < c.K) :
    (3 + ratio c.l*(1/(c.h:ℝ)))*n - ((c.b:ℝ)^2/3-c.b-2) ≤
      (P.card:ℝ)+4*c.b/3+3 := by
  have hu := c.low_forced he
  unfold D K at hu
  have hh := mul_le_mul (c.eta_budget hl hn) (ratio_two c.lo)
    (zero_le_one.trans (ratio_one c.lo)) (by norm_num)
  linarith only [hu,c.high_forced he,c.split_count P,hh,c.eta_pos]

lemma after_crossing (hl : c.b^2 ≤ c.l^c.L) (hn : n < c.b^2) (he : c.leave n P < c.K)
    (ht : c.K-c.b < c.take (n+1) P) :
    c.h*((c.b:ℝ)^2/3-c.b-2) - ((c.h:ℝ)-2)*n ≤
      (P.card:ℝ)+4*c.b/3+3 := by
  have h := lt_of_lt_of_le ht (c.take_le _ _)
  unfold K at h
  have h' := c.eta_budget (n:=n+1) hl hn
  push_cast at h h'
  have hu : (c.b:ℝ)^2/3-c.b-2-n ≤ (1/(c.h:ℝ))*c.low P := by
    linarith only [h,h',c.eta_le]
  have hh := mul_le_mul_of_nonneg_left hu c.hpos.le
  rw [← mul_assoc,mul_one_div_cancel c.hpos.ne',one_mul] at hh
  linarith only [hh,c.high_forced he,c.split_count P,c.bpos]

lemma crossed (ht : c.K-c.b < c.take n P) :
    ∃ j < n, c.take j P ≤ c.K-c.b ∧ c.K-c.b < c.take (j+1) P := by
  induction n with
  | zero =>
    have hh : c.take 0 P = 0 := by simp [take]
    exact (c.budget_pos.not_gt (hh ▸ ht)).elim
  | succ n ih =>
    rcases le_or_gt (c.take n P) (c.K-c.b) with h|h
    · exact ⟨n,Nat.lt_succ_self _,h,ht⟩
    obtain ⟨j,hj,hh⟩ := ih h
    exact ⟨j,by omega,hh⟩

theorem prefix_lower (hl : c.b^2 ≤ c.l^c.L)
    (hc : ∀ n ≤ c.b^2, Endpoints c.x (n*c.N) P) :
    rate c.l c.h*((c.b:ℝ)^2/3) ≤ (P.card:ℝ)+4*c.b+8 := by
  rcases le_or_gt (c.take (c.b^2) P) (c.K-c.b) with ht|ht
  · exact c.late ht (hc _ le_rfl)
  obtain ⟨j,hj,hs,hg⟩ := c.crossed ht
  have he := c.necessary (hc _ hj.le) hs
  have hh := crossing_bound c.lo (c.lo.trans c.mid)
    (c.before_crossing hl hj.le he) (c.after_crossing hl hj he hg)
  linarith only [hh,c.rate_bound,mul_le_mul_of_nonneg_right c.rate_bound c.bpos.le,c.bpos]

/-- The fixed-length test uses constant multiplier b and three
positions per period. -/
def repeatCount (b : ℕ) := ⌈((b:ℝ)^2-5*b)/3⌉₊

lemma repeat_low : ((c.b:ℝ)^2-5*c.b)/3 ≤ (repeatCount c.b:ℝ) := Nat.le_ceil _

lemma repeat_high : (repeatCount c.b:ℝ) ≤ ((c.b:ℝ)^2-5*c.b)/3 + 1 :=
  (Nat.ceil_lt_add_one (by nlinarith only [c.blo])).le

lemma repeated_mass (hl : c.L = 0) (hh : c.h = c.b) (P : Finset ℕ) :
    c.take (repeatCount c.b) P ≤ c.K-c.b := by
  apply (c.take_total ..).trans
  have he : c.η = 1/(c.b:ℝ) := by simp [η,hl,hh]
  rw [he,hl,hh,Nat.cast_zero,zero_add,mul_one]
  have h := c.bpos
  apply le_of_mul_le_mul_left _ h
  rw [show (c.b:ℝ)*((repeatCount c.b:ℝ)*(1+1/(c.b:ℝ)) +
      1/(c.b:ℝ)*repeatCount c.b) = (repeatCount c.b:ℝ)*(c.b+2:ℝ) by field_simp; ring]
  unfold K
  linarith only [mul_le_mul_of_nonneg_right c.repeat_high (by positivity : 0 ≤ (c.b:ℝ)+2),
    mul_le_mul_of_nonneg_left c.eta_le h.le,c.blo]

theorem fixed_lower (hl : c.L = 0) (hh : c.h = c.b)
    (hc : Endpoints c.x (repeatCount c.b*c.N) P) :
    (2*(c.b:ℝ)^2-11*c.b)/3 ≤ (P.card:ℝ) := by
  have he := c.necessary hc (c.repeated_mass hl hh P)
  linarith only [c.high_forced he,c.split_count P,c.low_nonneg P,c.repeat_low]

end Cycle

variable {A : Finset ℕ}

theorem fixed_lower (hb : 5 ≤ b) :
    ∃ (x : ℕ → Fin 1 → ℝ) (o : Orbit x b), (∀ j, o.scale j = b) ∧
      ∀ P, Endpoints x (Cycle.repeatCount b*3) P →
        (2*(b:ℝ)^2-11*b)/3 ≤ (P.card:ℝ) := by
  let c : Cycle := ⟨b,b,b,0,by omega,le_rfl,le_rfl,hb⟩
  refine ⟨c.x,c.orbit,fun j => ?_,fun P h => c.fixed_lower rfl rfl h⟩
  change c.mul (c.index j) = b
  simp [Cycle.mul,c]

/-- Only logarithmically many copies of the smallest multiplier per
period are needed. -/
def periodLength (l b : ℕ) := 2*Nat.clog l b + 3

theorem alphabet_lower (hb : 5 ≤ b) (s : Alphabet A l h b) :
    ∃ (x : ℕ → Fin 1 → ℝ) (o : Orbit x b), (∀ j, o.scale j ∈ A) ∧
      ∀ P, (∀ n ≤ b^2, Endpoints x (n*periodLength l b) P) →
        rate l h*((b:ℝ)^2/3) ≤ (P.card:ℝ)+4*b+8 := by
  let c : Cycle := ⟨l,h,b,2*Nat.clog l b,s.lo,(s.bounds h s.best).1,(s.bounds h s.best).2,hb⟩
  have he : c.b^2 ≤ c.l^c.L := by
    change b^2 ≤ l^(2*Nat.clog l b)
    rw [mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog s.lo b) _
  exact ⟨c.x,c.orbit,c.allowed s.least s.best s.greatest,fun _ hc => c.prefix_lower he hc⟩

theorem prefix_lower (hb : 5 ≤ b) :
    ∃ x : ℕ → Fin 1 → ℝ, Nonempty (Orbit x b) ∧
      ∀ P, (∀ n ≤ b^2, Endpoints x (n*periodLength 2 b) P) →
        35/48*(b:ℝ)^2 ≤ (P.card:ℝ)+4*b+8 := by
  obtain ⟨x,o,_,he⟩ := alphabet_lower hb (full_alphabet hb)
  refine ⟨x,⟨o⟩,fun P h => ?_⟩
  have hh := he P h
  rw [rate_exact] at hh
  linarith only [hh]

end Factor.Scalar

end
end TwoPrimeWindows.Returns
