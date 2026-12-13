module
public import TwoPrimeWindows.FactorGrowth

/-!
# Which pairs can determine the prefix cost?

The coefficient is indexed by the minimum and a maximizing step.
Only two unbounded families and nine other pairs are possible.
Each pair occurs for every sufficiently large maximum.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

namespace Price

abbrev Entry := ℕ × ℕ

def value (p : Entry) : ℝ := rate p.1 p.2 - 2

def Admitted (p : Entry) : Prop :=
  (p.1 = 2 ∧ 3 ≤ p.2) ∨ (p.1 = 3 ∧ 3 ≤ p.2 ∧ p.2 ≤ 9) ∨
    (p.1 = 4 ∧ 4 ≤ p.2 ∧ p.2 ≤ 5) ∨ (5 ≤ p.1 ∧ p.2 = p.1)

def Initial (p : Entry) : Prop :=
  (p.1 = 2 ∧ 3 ≤ p.2 ∧ p.2 ≤ 16) ∨ (p.1 = 3 ∧ 3 ≤ p.2 ∧ p.2 ≤ 9) ∨
    (p.1 = 4 ∧ 4 ≤ p.2 ∧ p.2 ≤ 5) ∨ (5 ≤ p.1 ∧ p.1 ≤ 7 ∧ p.2 = p.1)

variable {A : Finset ℕ} {l h b : ℕ} {p q : Entry}

lemma Initial.admit (hp : Initial p) : Admitted p := by
  unfold Initial at hp
  unfold Admitted
  omega

lemma bounds (hp : Admitted p) : 2 ≤ p.1 ∧ p.1 ≤ p.2 ∧ 3 ≤ p.2 := by
  unfold Admitted at hp
  omega

lemma split (hp : Admitted p) :
    Initial p ∨ (p.1 = 2 ∧ 17 ≤ p.2) ∨ (8 ≤ p.1 ∧ p.2 = p.1) := by
  unfold Initial
  unfold Admitted at hp
  omega

lemma pos (hp : Admitted p) : 0 < value p := by
  have hx : (3:ℝ) ≤ p.2 := by exact_mod_cast (bounds hp).2.2
  have hρ := ratio_gt (bounds hp).1
  rw [value,rate,add_sub_cancel_left]
  exact div_pos (mul_pos (by linarith only [hρ]) (by linarith only [hx]))
    (rate_den (bounds hp).1 _)

theorem admitted (hb : 5 ≤ b) (s : Alphabet A l h b) : Admitted (l,h) := by
  have ht := s.three hb
  have hi := (s.bounds h s.best).1
  have hl := s.lo
  simp only [Admitted]
  by_cases he : l = 2
  · omega
  by_cases hd : l = h
  · omega
  have hh : (l-2)*(h-2) < 8 := by
    by_contra! hu
    have hk := lt_of_le_of_ne hi hd
    have hf := (rate_compare hl hl hk).mpr hu
    exact he ((rate_tie hl hl hk).mp (le_antisymm hf (s.top l s.least))).1
  by_cases hr : l = 3
  · subst l
    norm_num at hh
    omega
  by_cases hr : l = 4
  · subst l
    norm_num at hh
    omega
  have := Nat.mul_le_mul (show 3 ≤ l-2 by omega) (show 4 ≤ h-2 by omega)
  omega

lemma lower_comparison (hp : Admitted p) : rate p.1 p.1 ≤ rate p.1 p.2 := by
  obtain ⟨hl,hh,_⟩ := bounds hp
  rcases hh.eq_or_lt with he|he
  · rw [he]
  have ht : (p.1-2)*(p.2-2) < 8 := by
    rcases hp with h|h|h|h
    · rw [h.1]; norm_num
    · rw [h.1]; norm_num; omega
    · rw [h.1]; norm_num; omega
    omega
  exact (lt_of_not_ge (fun hu => ht.not_ge ((rate_compare hl hl he).mp hu))).le

/-- A set of at most three multipliers realizing the pair. -/
def support (p : Entry) (b : ℕ) : Finset ℕ := {p.1,p.2,b}

theorem realizes (hp : Admitted p) (hb : 10 ≤ b) (hh : p.2 ≤ b) :
    Alphabet (support p b) p.1 p.2 b := by
  obtain ⟨hl,hr,ht⟩ := bounds hp
  refine ⟨hl,by simp [support],by simp [support],by simp [support],?_,?_⟩
  · intro i hi
    simp only [support,mem_insert,mem_singleton] at hi
    omega
  intro i hi
  simp only [support,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|he'
  · exact lower_comparison hp
  · exact le_rfl
  rw [he']
  rcases hh.eq_or_lt with he|he
  · rw [he]
  exact (rate_compare hl (by omega) he).mpr (Nat.mul_le_mul
    (show 1 ≤ p.2-2 by omega) (show 8 ≤ b-2 by omega))

theorem admitted_iff : Admitted p ↔
    ∃ (B : Finset ℕ) (b : ℕ), 5 ≤ b ∧ Alphabet B p.1 p.2 b := by
  refine ⟨fun hp => ⟨_,max 10 p.2,by omega,realizes hp (le_max_left ..) (le_max_right ..)⟩,?_⟩
  rintro ⟨B,b,hb,hs⟩
  exact admitted hb hs

/-- Reduce the two ties for minimum two and the two coincidences
between different minima to one representative per value. -/
def key (p : Entry) : Entry :=
  if p = (2,6) then (2,4)
  else if p = (2,10) ∨ p = (3,5) then (2,3)
  else if p = (6,6) then (3,3)
  else p

lemma key_outside (ha : ¬Initial p) : key p = p := by
  rcases p with ⟨l,h⟩
  simp only [Initial] at ha
  unfold key
  split_ifs <;> first | rfl | (simp only [Prod.mk.injEq] at *; omega)

lemma key_initial (ha : Initial p) : Initial (key p) := by
  unfold key
  split_ifs <;> first | exact ha | (unfold Initial; norm_num)

end Price

end Factor.Scalar

end
end TwoPrimeWindows.Returns
