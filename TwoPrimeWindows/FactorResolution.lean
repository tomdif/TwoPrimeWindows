module
public import TwoPrimeWindows.FactorSpacing

/-!
# Recovering a coefficient from a prefix cost

Each observation consists of a real value and an allowed absolute
error. The resolution threshold for these intervals is exact.
Applying it to actual integer budgets gives a sufficient condition.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

namespace Price

variable {T b : ℕ} {p q : Entry} {x y e : ℝ}

def center (b : ℕ) (p : Entry) := rate p.1 p.2*((b:ℝ)^2/3)

def Fits (b : ℕ) (e y : ℝ) (p : Entry) := |y - center b p| ≤ e

def Resolution (T b : ℕ) (e : ℝ) :=
  ∀ p q : Entry, Admitted p → Admitted q → p.2 ≤ T → q.2 ≤ T →
    ∀ y, Fits b e y p → Fits b e y q → key p = key q

lemma centers (b : ℕ) (p q : Entry) :
    center b p - center b q = (value p - value q)*((b:ℝ)^2/3) := by
  unfold center value
  ring

lemma shared (hp : Fits b e y p) (hq : Fits b e y q) :
    |value p - value q| * (b:ℝ)^2 ≤ 6*e := by
  have he : |center b p - center b q| ≤ 2*e := by
    have h := abs_le.mp hp
    have k := abs_le.mp hq
    apply abs_le.mpr
    constructor <;> linarith only [h.1,h.2,k.1,k.2]
  rw [centers,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)^2/3)] at he
  linarith only [he]

lemma midpoint (he : (value p - value q)*(b:ℝ)^2 ≤ 6*e)
    (hd : value q ≤ value p) : ∃ y, Fits b e y p ∧ Fits b e y q := by
  refine ⟨(center b p + center b q)/2,?_⟩
  have hh : 0 ≤ (value p - value q)*(b:ℝ)^2 :=
    mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg _)
  unfold Fits
  constructor <;> apply abs_le.mpr <;> constructor <;>
    linarith only [he,hh,centers b p q]

theorem resolution_iff (ht : 3 ≤ T) :
    Resolution T b e ↔ 6*e < spacing T*(b:ℝ)^2 := by
  constructor
  · intro hr
    by_contra! he
    obtain ⟨p,q,hp,hq,hu,hv,hw⟩ := closest ht
    have hd := positive T
    rw [← hw] at he hd
    obtain ⟨y,ha,hc⟩ := midpoint he (sub_nonneg.mp hd.le)
    have hh := (value_eq_iff hp hq).mpr (hr p q hp hq hu hv y ha hc)
    exact hd.not_ge (by rw [hh,sub_self])
  intro he p q hp hq hu hv y hy hy'
  rcases distinct hp hq hu hv with h|h
  · exact h.1
  exact (he.not_ge ((mul_le_mul_of_nonneg_right h.2 (sq_nonneg _)).trans
    (shared hy hy'))).elim

lemma prefix_fits {A : Finset ℕ} (R : Rule) (hb : 5 ≤ b)
    (s : Alphabet A p.1 p.2 b) : Fits b 11 (H R A b) p := prefix_eleven R hb s

theorem prefix_inverse {A A' : Finset ℕ} {l h l' h' : ℕ} (R S : Rule)
    (hb : 5 ≤ b) (s : Alphabet A l h b) (s' : Alphabet A' l' h' b)
    (hu : h ≤ T) (hv : h' ≤ T) (ht : 66 < spacing T*(b:ℝ)^2)
    (he : H R A b = H S A' b) : key (l,h) = key (l',h') := by
  have hr : Resolution T b 11 :=
    (resolution_iff ((s.three hb).trans hu)).mpr (by linarith only [ht])
  apply hr (l,h) (l',h') (admitted hb s) (admitted hb s') hu hv (H R A b)
    (prefix_fits (p:=(l,h)) R hb s)
  rw [he]
  exact prefix_fits (p:=(l',h')) S hb s'

/-- The exact minimum is taken over coefficients of genuine sets
of multipliers with the same given maximum. -/
theorem spacing_realized (ht : 3 ≤ T) (hb : 10 ≤ b) (hx : T ≤ b) :
    ∃ p q, Alphabet (support p b) p.1 p.2 b ∧ Alphabet (support q b) q.1 q.2 b ∧
      p.2 ≤ T ∧ q.2 ≤ T ∧ rate p.1 p.2 - rate q.1 q.2 = spacing T := by
  obtain ⟨p,q,hp,hq,hu,hv,hw⟩ := closest ht
  refine ⟨p,q,realizes hp hb (hu.trans hx),realizes hq hb (hv.trans hx),hu,hv,?_⟩
  unfold value at hw
  linarith only [hw]

end Price

end Factor.Scalar

end
end TwoPrimeWindows.Returns
