module
public import TwoPrimeWindows.FactorLimits

/-!
# All limiting normalized costs

Both the normalized gap and the scaled prefix excess approach the
same explicit set of rational coefficients. Each is realized and
the only accumulation point of the coefficient set is zero.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

namespace Price

open Filter Topology

structure Problem where
  A : Finset ℕ
  b : ℕ
  entry : Entry
  big : 5 ≤ b
  allowed : Alphabet A entry.1 entry.2 b
  prefixRule : Rule
  fixedRule : Rule

def Problem.gap (u : Problem) :=
  3*((H u.prefixRule u.A u.b:ℝ) - F u.fixedRule u.A u.b)/(u.b:ℝ)^2

def Problem.excess (u : Problem) :=
  3*(H u.prefixRule u.A u.b:ℝ)/(u.b:ℝ)^2 - 2

lemma Problem.valid (u : Problem) : Admitted u.entry := admitted u.big u.allowed

lemma Problem.excess_error (u : Problem) :
    |u.excess - value u.entry| ≤ 20/u.b := by
  have hb : (5:ℝ) ≤ u.b := by exact_mod_cast u.big
  have hp : (0:ℝ) < u.b := by linarith only [hb]
  have hh := abs_le.mp (prefix_eleven u.prefixRule u.big u.allowed)
  rw [abs_le]
  unfold excess value
  constructor <;> field_simp <;> linarith only [hh.1,hh.2,hb]

lemma Problem.gap_error (u : Problem) :
    |u.gap - value u.entry| ≤ 20/u.b := by
  have hb : (5:ℝ) ≤ u.b := by exact_mod_cast u.big
  have hp : (0:ℝ) < u.b := by linarith only [hb]
  have hh := gap_window u.prefixRule u.fixedRule u.big u.allowed u.allowed
  unfold gapCenter at hh
  rw [abs_le]
  unfold gap value
  constructor <;> field_simp <;> linarith only [hh.1,hh.2,hb,
    mul_le_mul_of_nonneg_right (ratio_one u.allowed.lo) hp.le,
    mul_le_mul_of_nonneg_right (ratio_two u.allowed.lo) hp.le]

variable {u : ℕ → Problem} {z : ℝ}

lemma transfer {f : Problem → ℝ} (hu : Tendsto (fun n => (u n).b) atTop atTop)
    (hh : ∀ p, |f p - value p.entry| ≤ 20/p.b) :
    Tendsto (fun n => f (u n)) atTop (𝓝 z) ↔
      Tendsto (fun n => value (u n).entry) atTop (𝓝 z) := by
  have he : Tendsto (fun n => (20:ℝ)/(u n).b) atTop (𝓝 0) := by
    have hx := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp hu
    simpa only [Function.comp_def,mul_one_div,mul_zero] using hx.const_mul (20:ℝ)
  have hd : Tendsto (fun n => f (u n) - value (u n).entry) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun n => -((20:ℝ)/(u n).b)) atTop (𝓝 0) by simpa using he.neg) he
    · exact fun n => (abs_le.mp (hh _)).1
    exact fun n => (abs_le.mp (hh _)).2
  constructor <;> intro h
  · simpa only [sub_sub_cancel,sub_zero] using h.sub hd
  simpa only [sub_add_cancel,zero_add] using hd.add h

theorem gap_alternatives (hu : Tendsto (fun n => (u n).b) atTop atTop) :
    Tendsto (fun n => (u n).gap) atTop (𝓝 z) ↔
      (z = 0 ∧ Tendsto (fun n => (u n).entry.2) atTop atTop) ∨
      ∃ p, Admitted p ∧ z = value p ∧ ∀ᶠ n in atTop, key (u n).entry = key p :=
  (transfer hu Problem.gap_error).trans (alternatives fun n => (u n).valid)

theorem excess_iff_gap (hu : Tendsto (fun n => (u n).b) atTop atTop) :
    Tendsto (fun n => (u n).excess) atTop (𝓝 z) ↔
    Tendsto (fun n => (u n).gap) atTop (𝓝 z) :=
  (transfer hu Problem.excess_error).trans (transfer hu Problem.gap_error).symm

def singleton (n : ℕ) : Problem where
  A := {n+10}
  b := n+10
  entry := (n+10,n+10)
  big := by omega
  allowed := ⟨by simp,by simp,by simp,by simp,by simp,by simp⟩
  prefixRule := .endpoints
  fixedRule := .endpoints

def realize (p : Entry) (hp : Admitted p) (n : ℕ) : Problem where
  A := support p (n+10+p.2)
  b := n+10+p.2
  entry := p
  big := by omega
  allowed := realizes hp (by omega) (by omega)
  prefixRule := .endpoints
  fixedRule := .endpoints

/-- Exactly the possible limits of three times the normalized gap,
allowing a different multiplier set at every index. -/
theorem gap_limits :
    (∃ v : ℕ → Problem, Tendsto (fun n => (v n).b) atTop atTop ∧
      Tendsto (fun n => (v n).gap) atTop (𝓝 z)) ↔ z = 0 ∨ ∃ p, Admitted p ∧ z = value p := by
  constructor
  · rintro ⟨v,hv,hg⟩
    rcases (gap_alternatives hv).mp hg with ⟨h,_⟩|⟨p,hp,he,_⟩
    · exact Or.inl h
    exact Or.inr ⟨p,hp,he⟩
  rintro (rfl|⟨p,hp,rfl⟩)
  · have ht : Tendsto (fun n => (singleton n).b) atTop atTop := by
      apply tendsto_atTop.mpr
      exact fun k => eventually_atTop.mpr ⟨k,fun n h => by change k ≤ n+10; omega⟩
    exact ⟨singleton,ht,(gap_alternatives ht).mpr (Or.inl ⟨rfl,ht⟩)⟩
  have ht : Tendsto (fun n => (realize p hp n).b) atTop atTop := by
    apply tendsto_atTop.mpr
    exact fun k => eventually_atTop.mpr ⟨k,fun n h => by change k ≤ n+10+p.2; omega⟩
  exact ⟨realize p hp,ht,(gap_alternatives ht).mpr
    (Or.inr ⟨p,hp,rfl,Eventually.of_forall fun _ => rfl⟩)⟩

end Price

end Factor.Scalar

end
end TwoPrimeWindows.Returns
