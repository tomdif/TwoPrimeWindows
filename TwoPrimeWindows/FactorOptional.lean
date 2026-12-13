module
public import TwoPrimeWindows.FactorBands

/-!
# Many sets with the same six exact costs

On the interval of multiplier sets containing two, five and b,
the sum of all six budgets varies by at most 123. A monotone
integer-valued function with bounded variation is constant on
a large interval of subsets.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

namespace Price

variable {A B : Finset ℕ} {b r k : ℕ}

/-- There are r optional elements that may be chosen independently
without changing f. The initial and final sets need not coincide
with the ends of the constant interval. -/
theorem constant_interval {f : Finset ℕ → ℕ} (hf : Monotone f)
    (ha : A ⊆ B) (hh : f B ≤ f A + k) (hc : (k+1)*r ≤ (B \ A).card) :
    ∃ C D : Finset ℕ, A ⊆ C ∧ C ⊆ B ∧ D ⊆ B \ C ∧ D.card = r ∧
      ∀ U ⊆ D, f (C ∪ U) = f C := by
  induction k generalizing A with
  | zero =>
    obtain ⟨D,hd,hr⟩ := exists_subset_card_eq (show r ≤ (B \ A).card by simpa using hc)
    refine ⟨A,D,subset_rfl,ha,hd,hr,fun U hu => ?_⟩
    have hs := union_subset ha ((hu.trans hd).trans sdiff_subset)
    exact le_antisymm ((hf hs).trans hh) (hf subset_union_left)
  | succ k ih =>
    have ht : r ≤ (B \ A).card := by rw [Nat.succ_mul] at hc; omega
    obtain ⟨D,hd,hr⟩ := exists_subset_card_eq ht
    have hs := union_subset ha (hd.trans sdiff_subset)
    rcases le_or_gt (f (A ∪ D)) (f A) with h|h
    · refine ⟨A,D,subset_rfl,ha,hd,hr,fun U hu => ?_⟩
      exact le_antisymm ((hf (union_subset_union_right hu)).trans h)
        (hf subset_union_left)
    have he : (k+1)*r ≤ (B \ (A ∪ D)).card := by
      rw [show B \ (A ∪ D) = (B \ A) \ D by ext; simp; tauto,
        card_sdiff_of_subset hd,hr]
      rw [Nat.succ_mul] at hc
      omega
    obtain ⟨C,E,hu,hv,hw⟩ := ih hs (by omega) he
    exact ⟨C,E,subset_union_left.trans hu,hv,hw⟩

def six (b : ℕ) (A : Finset ℕ) :=
  F .endpoints A b + F .divisors A b + F .modular A b +
  H .endpoints A b + H .divisors A b + H .modular A b

lemma six_mono (b : ℕ) : Monotone (six b) := by
  intro A B ha
  unfold six
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (fixed_mono _ ha) (fixed_mono _ ha)) (fixed_mono _ ha)) (prefix_mono _ ha))
    (prefix_mono _ ha)) (prefix_mono _ ha)

lemma six_same (ha : A ⊆ B) (he : six b B = six b A) (R : Rule) :
    F R B b = F R A b ∧ H R B b = H R A b := by
  have h₀ := fixed_mono (b:=b) .endpoints ha
  have h₁ := fixed_mono (b:=b) .divisors ha
  have h₂ := fixed_mono (b:=b) .modular ha
  have h₃ := prefix_mono (b:=b) .endpoints ha
  have h₄ := prefix_mono (b:=b) .divisors ha
  have h₅ := prefix_mono (b:=b) .modular ha
  unfold six at he
  cases R <;> omega

lemma six_range (hb : 5 ≤ b) : six b (Icc 2 b) ≤ six b {2,5,b} + 123 := by
  have s := full_alphabet hb
  have h₀ := same_extremes .endpoints .endpoints hb s s.reduce
  have h₁ := same_extremes .divisors .divisors hb s s.reduce
  have h₂ := same_extremes .modular .modular hb s s.reduce
  have h₃ := same_three .endpoints .endpoints hb s s.reduce
  have h₄ := same_three .divisors .divisors hb s s.reduce
  have h₅ := same_three .modular .modular hb s s.reduce
  unfold six
  omega

/-- A cube of multiplier sets on which every budget is constant.
All 2^r subsets of D may be inserted in C. Each resulting set has
the same minimum, maximum and maximizing step. -/
theorem optional_letters (hb : 5 ≤ b) (hr : 124*r+4 ≤ b) :
    ∃ C D : Finset ℕ, ({2,5,b} : Finset ℕ) ⊆ C ∧ C ⊆ Icc 2 b ∧
      D ⊆ Icc 2 b \ C ∧ D.card = r ∧
      ∀ U ⊆ D, ∀ R : Rule, F R (C ∪ U) b = F R C b ∧ H R (C ∪ U) b = H R C b := by
  let A := ({2,5,b} : Finset ℕ)
  have hs : A ⊆ Icc 2 b := by
    intro i hi
    simp only [A,mem_insert,mem_singleton] at hi
    exact mem_Icc.mpr (by omega)
  have hc : A.card ≤ 3 := by
    apply (card_insert_le ..).trans
    apply Nat.succ_le_succ
    apply (card_insert_le ..).trans
    simp
  have he : (123+1)*r ≤ (Icc 2 b \ A).card := by
    rw [card_sdiff_of_subset hs,Nat.card_Icc]
    omega
  obtain ⟨C,D,h₀,h₁,h₂,h₃,h₄⟩ := constant_interval (six_mono b) hs (six_range hb) he
  exact ⟨C,D,h₀,h₁,h₂,h₃,fun U hu => six_same subset_union_left (h₄ U hu)⟩

end Price

end Factor.Scalar

end
end TwoPrimeWindows.Returns
