module
public import TwoPrimeWindows.ReturnClasses
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod

/-!
# Weights for a layer index and a set of carries

The weight of a list drops exponentially in its number of entries. The
sum over all lists is just the expansion of a finite product.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset Real
noncomputable section
variable {κ β : Type*} {T : Finset β} {L : ℕ} {a E Y : ℝ}

def records (L : ℕ) (T : Finset β) := Finset.range L ×ˢ T.powerset

def recordPrice (E a : ℝ) (p : ℕ × Finset β) : ℝ := exp (-E/8) * exp (-a)^p.2.card

lemma recordPrice_nonneg (E a : ℝ) (p : ℕ × Finset β) :
    0 ≤ recordPrice E a p := by
  unfold recordPrice
  positivity

lemma binomial_bound {x : ℝ} {n : ℕ} (hx : 0 ≤ x) (h : x ≤ 1)
    (hc : n*x ≤ 1/2) : (1+x)^n ≤ 2 := by
  have he : 1/2 ≤ (1-x)^n := by
    have hp := one_add_mul_le_pow (show (-2:ℝ) ≤ -x by linarith) n
    rw [sub_eq_add_neg]
    apply le_trans _ hp
    linarith
  have h₀ : 0 ≤ (1+x)^n := by positivity
  have h₁ : ((1+x)*(1-x))^n ≤ 1 :=
    pow_le_one₀ (mul_nonneg (by positivity) (by linarith)) (by nlinarith)
  rw [mul_pow] at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_left he h₀]

lemma record_budget (ha : 0 ≤ a) (ht : T.card*exp (-a) ≤ 1/2)
    (hl : L*exp (-E/8) ≤ 1/24) :
    ∑ z ∈ records L T, recordPrice E a z ≤ 1/12 := by
  have hp : ∑ A ∈ T.powerset, exp (-a)^A.card = (1+exp (-a))^T.card := by
    have h := prod_one_add (f:=fun _ : β => exp (-a)) T
    simpa using h.symm
  rw [records,sum_product]
  simp only [recordPrice,← mul_sum,hp,sum_const,card_range,nsmul_eq_mul]
  rw [← mul_assoc]
  have he := binomial_bound (exp_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr ha)) ht
  have hn : 0 ≤ (L:ℝ) * exp (-E/8) := by positivity
  linarith only [hl,mul_le_mul_of_nonneg_left he hn]

lemma record_pays (p : ℕ × Finset β) (he : E ≤ Y) (h : 8*a*p.2.card ≤ Y) :
    exp (-Y/4) ≤ recordPrice E a p := by
  rw [recordPrice,← exp_nat_mul,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

namespace Spectrum

variable [Sub κ] {S : Spectrum κ} {I C W : Finset ℕ}

theorem code_of_records (ha : 0 ≤ a) (ht : T.card*exp (-a) ≤ 1/2)
    (hl : L*exp (-E/8) ≤ 1/24) (f : κ → ℕ × Finset β)
    (hf : ∀ k ∈ S.misses I W E, f k ∈ records L T)
    (hp : ∀ k ∈ S.misses I W E, 8*a*(f k).2.card ≤ S.energy I k)
    (hn : ∀ k ∈ S.misses I W E, ∀ l ∈ S.misses I W E, f k=f l →
      S.energy I l ≤ S.energy I k → 16*S.energy C (k-l) ≤ S.energy I k) :
    Nonempty (S.Code I C W E (records L T)) := by
  refine ⟨⟨f,recordPrice E a,fun _ _ => recordPrice_nonneg ..,
    record_budget ha ht hl,hf,?_,hn⟩⟩
  intro k hk
  have hh := (S.mem_high.mp (S.mem_misses.mp hk).1).2
  exact record_pays _ hh.le (hp k hk)

end Spectrum
end
end TwoPrimeWindows.Returns
