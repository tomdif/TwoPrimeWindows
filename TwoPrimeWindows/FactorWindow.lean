module
public import TwoPrimeWindows.FactorLength
public import TwoPrimeWindows.FactorAccuracy

/-!
# The second term in fixed-length correction

The extreme multipliers determine the worst budget within a constant.
The lower test uses only those multipliers and the two endpoints.
Every prefix problem pays at least a linear premium, even when the
set of multipliers has only one element.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

variable {A A' : Finset ℕ} {l h h' b : ℕ}

theorem specified_test (hb : 5 ≤ b) (hl : 2 ≤ l) (hlb : l ≤ b) :
    ∃ (x : ℕ → Fin 1 → ℝ) (o : Orbit x b), (∀ j, o.scale j ∈ ({l,b} : Finset ℕ)) ∧
      ∀ P, Endpoints x (Cycle.rounds b * periodLength l b) P →
        fixedCenter l b - 7 < (P.card:ℝ) := by
  let c : Cycle := ⟨l,b,b,2*Nat.clog l b,hl,hlb,le_rfl,hb⟩
  have he : c.b^2 ≤ c.l^c.L := by
    change b^2 ≤ l^(2*Nat.clog l b)
    rw [mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog hl b) _
  exact ⟨c.x,c.orbit,c.allowed (by simp [c]) (by simp [c]) (by simp [c]),
    fun _ hc => c.specified_lower rfl he hc⟩

lemma outer_letters (s : Alphabet A l h b) : ({l,b} : Finset ℕ) ⊆ A :=
  insert_subset s.least (singleton_subset_iff.mpr s.greatest)

lemma outer_alphabet (hl : 2 ≤ l) (hh : l ≤ b) :
    ∃ h, Alphabet {l,b} l h b := by
  obtain ⟨a,ha,ht⟩ := exists_max_image ({l,b} : Finset ℕ) (rate l) (by simp)
  refine ⟨a,hl,by simp,ha,by simp,?_,ht⟩
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  omega

open scoped Classical
variable (R S : Rule)

theorem fixed_window (hb : 5 ≤ b) (s : Alphabet A l h b) :
    fixedCenter l b - 7 < (F R A b:ℝ) ∧
      (F R A b:ℝ) ≤ fixedCenter l b + 13 := by
  constructor
  · obtain ⟨x,o,hx,ht⟩ := specified_test hb s.lo (s.bounds b s.greatest).1
    have hs : Fixed R A b (F R A b) := Nat.find_spec (fixed_exists R A b)
    obtain ⟨P,hp,hh⟩ := hs x o (fun j => outer_letters s (hx j))
      (Cycle.rounds b * periodLength l b)
    exact (ht P (works_endpoints R hh)).trans_le (by exact_mod_cast hp)
  have hm : 0 ≤ fixedCenter l b + 13 := by
    linarith only [fixedCenter_floor (b:=b) s.lo,base_nonneg hb]
  apply (Nat.le_floor_iff hm).mp
  apply Nat.find_min' (fixed_exists R A b)
  intro x o hx n
  obtain ⟨P,_,hp,hc⟩ := fixed_upper_accurate hb s o hx n
  exact ⟨P,Nat.le_floor hp,robust_works R o hc⟩

theorem same_extremes (hb : 5 ≤ b) (s : Alphabet A l h b) (s' : Alphabet A' l h' b) :
    F R A b ≤ F S A' b + 19 := by
  have he : (F R A b:ℝ) < F S A' b + (20:ℝ) := by
    linarith only [(fixed_window R hb s).2,(fixed_window S hb s').1]
  have ht : F R A b < F S A' b + 20 := by exact_mod_cast he
  omega

theorem two_steps (hb : 5 ≤ b) (s : Alphabet A l h b) :
    F .modular A b ≤ F .endpoints {l,b} b + 19 := by
  obtain ⟨h',hh⟩ := outer_alphabet s.lo (s.bounds b s.greatest).1
  exact same_extremes .modular .endpoints hb s hh

end Factor.Scalar

end
end TwoPrimeWindows.Returns
