module
public import TwoPrimeWindows.FactorFine
public import TwoPrimeWindows.FactorTight
public import TwoPrimeWindows.FactorCost

/-!
# A uniform additive error for all prefix lengths

A bound independent of the allowed multipliers and the step bound
localizes the optimal prefix cost. Changing the splitting rule or
removing all but three multipliers can cost only a bounded amount.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

variable {A A' : Finset ℕ} {l h b : ℕ}

theorem Alphabet.three (hb : 5 ≤ b) (s : Alphabet A l h b) : 3 ≤ h := by
  have hi := s.lo.trans (s.bounds h s.best).1
  by_contra! he
  have he' : h = 2 := by omega
  have ht := s.top b s.greatest
  rw [he'] at ht
  have hb' : (5:ℝ) ≤ b := by exact_mod_cast hb
  have hh : 0 < ratio l*((b:ℝ)-2)/(b*((b:ℝ)+1)+ratio l) :=
    div_pos (mul_pos (zero_lt_one.trans_le (ratio_one s.lo)) (by linarith)) (rate_den s.lo b)
  norm_num [rate] at ht
  linarith only [ht,hh]

lemma Alphabet.reduce (s : Alphabet A l h b) : Alphabet {l,h,b} l h b := by
  have hs : ({l,h,b} : Finset ℕ) ⊆ A :=
    insert_subset s.least (insert_subset s.best (singleton_subset_iff.mpr s.greatest))
  exact ⟨s.lo,by simp,by simp,by simp,fun _ ha => s.bounds _ (hs ha),
    fun _ ha => s.top _ (hs ha)⟩

theorem tight_alphabet_lower (hb : 5 ≤ b) (s : Alphabet A l h b) :
    ∃ (x : ℕ → Fin 1 → ℝ) (o : Orbit x b), (∀ j, o.scale j ∈ A) ∧
      ∀ P, (∀ n ≤ b^2, Endpoints x (n*periodLength l b) P) →
        rate l h*((b:ℝ)^2/3) ≤ (P.card:ℝ)+39 := by
  let c : Cycle := ⟨l,h,b,2*Nat.clog l b,s.lo,(s.bounds h s.best).1,(s.bounds h s.best).2,hb⟩
  have he : c.b^2 ≤ c.l^c.L := by
    change b^2 ≤ l^(2*Nat.clog l b)
    rw [mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog s.lo b) _
  exact ⟨c.x,c.orbit,c.allowed s.least s.best s.greatest,
    fun _ hc => c.tight_lower he (s.three hb) hc⟩

open scoped Classical
variable (R S : Rule)

theorem prefix_window (hb : 5 ≤ b) (s : Alphabet A l h b) :
    rate l h*((b:ℝ)^2/3) - 39 ≤ (H R A b:ℝ) ∧
      (H R A b:ℝ) ≤ rate l h*((b:ℝ)^2/3)+11 := by
  constructor
  · obtain ⟨x,o,hx,ht⟩ := tight_alphabet_lower hb s
    have hs : Prefix R A b (H R A b) := Nat.find_spec (prefix_exists R A b)
    obtain ⟨P,hp,hh⟩ := hs x o hx
    have hp' : (P.card:ℝ) ≤ H R A b := by exact_mod_cast hp
    linarith only [ht P (fun n _ => works_endpoints R (hh _)),hp']
  let M := rate l h*((b:ℝ)^2/3)+11
  have hm : 0 ≤ M := by
    have : 0 < rate l h := lt_of_lt_of_le (by norm_num)
      (rate_low s.lo (s.lo.trans (s.bounds h s.best).1))
    unfold M
    positivity
  apply (Nat.le_floor_iff hm).mp
  apply Nat.find_min' (prefix_exists R A b)
  intro x o hx
  obtain ⟨P,hc,hh⟩ := tight_upper hb o (s.coefficient o hx)
  exact ⟨P,Nat.le_floor hc,fun n => robust_works R o (hh n)⟩

theorem compare_rules (hb : 5 ≤ b) (s : Alphabet A l h b) (s' : Alphabet A' l h b) :
    H R A b ≤ H S A' b + 50 := by
  have hh : (H R A b:ℝ) ≤ H S A' b + (50:ℝ) := by
    linarith only [(prefix_window R hb s).2,(prefix_window S hb s').1]
  exact_mod_cast hh

/-- An orbit restricted to the three multipliers with just two choices
per position already recovers the full worst cost up to 50 positions. -/
theorem three_steps (hb : 5 ≤ b) (s : Alphabet A l h b) :
    H .modular A b ≤ H .endpoints {l,h,b} b + 50 :=
  compare_rules .modular .endpoints hb s s.reduce

theorem full_window (hb : 5 ≤ b) :
    35*(b:ℝ)^2/48-39 ≤ (H R (Icc 2 b) b:ℝ) ∧
      (H R (Icc 2 b) b:ℝ) ≤ 35*(b:ℝ)^2/48+11 := by
  have hh := prefix_window R hb (full_alphabet hb)
  rw [rate_exact] at hh
  constructor <;> linarith only [hh.1,hh.2]

theorem fixed_nine (hb : 5 ≤ b) (A : Finset ℕ) :
    (F R A b:ℝ) ≤ 2*((b:ℝ)*(b+1)/3)+9 := by
  let M := 2*(unitScale b/3)+9
  have hm : 0 ≤ M := by unfold M unitScale; positivity
  apply (Nat.le_floor_iff hm).mp
  apply Nat.find_min' (fixed_exists R A b)
  intro x o _ n
  obtain ⟨P,_,hc,hh⟩ := (weights o).fixed_mask_tight n (target_size hb).1
  exact ⟨P,Nat.le_floor hc,robust_works R o (correct o hh)⟩

theorem gap_full (hb : 5 ≤ b) :
    (b:ℝ)^2/16 - 2*b/3-48 ≤
      (H R (Icc 2 b) b:ℝ) - F S (Icc 2 b) b ∧
    (H R (Icc 2 b) b:ℝ) - F S (Icc 2 b) b ≤ (b:ℝ)^2/16 + 11*b/3+11 := by
  obtain ⟨h₁,h₂⟩ := full_window R hb
  have hl := (fixed_cost S hb (full_alphabet hb).greatest).1
  constructor <;> linarith only [h₁,h₂,hl,fixed_nine S hb (Icc 2 b)]

/-- A sufficient threshold. The least possible threshold is not asserted. -/
theorem gap_from_34 (hb : 34 ≤ b) : F S (Icc 2 b) b < H R (Icc 2 b) b := by
  have hp : (34:ℝ) ≤ b := by exact_mod_cast hb
  have hh := (gap_full R S (by omega : 5 ≤ b)).1
  have h : (F S (Icc 2 b) b:ℝ) < H R (Icc 2 b) b := by nlinarith only [hp,hh]
  exact_mod_cast h

lemma single_rate (hb : 5 ≤ b) :
    rate b b*((b:ℝ)^2/3) = (2*(b:ℝ)^2+b-2)/3 := by
  have hp : (5:ℝ) ≤ b := by exact_mod_cast hb
  have ht := rate_den (show 2 ≤ b by omega) b
  have hv : 0 < (b:ℝ)-1 := by linarith
  unfold rate
  field_simp
  unfold ratio
  field_simp
  ring

lemma pair_rate (hb : 5 ≤ b) :
    2*(b:ℝ)*(b+1)/3-2 ≤ rate 2 b*((b:ℝ)^2/3) ∧
      rate 2 b*((b:ℝ)^2/3) ≤ 2*(b:ℝ)*(b+1)/3 := by
  have hp : (5:ℝ) ≤ b := by exact_mod_cast hb
  have he : ratio 2 = 2 := by norm_num [ratio]
  rw [rate,he]
  constructor <;> field_simp <;> nlinarith only [hp]

theorem single_window (hb : 5 ≤ b) :
    (2*(b:ℝ)^2+b-2)/3-39 ≤ (H R {b} b:ℝ) ∧
      (H R {b} b:ℝ) ≤ (2*(b:ℝ)^2+b-2)/3+11 := by
  have ha : Alphabet {b} b b b :=
    ⟨by omega,by simp,by simp,by simp,by simp,by simp⟩
  have hh := prefix_window R hb ha
  rwa [single_rate hb] at hh

theorem pair_window (hb : 5 ≤ b) :
    2*(b:ℝ)*(b+1)/3-41 ≤ (H R {2,b} b:ℝ) ∧
      (H R {2,b} b:ℝ) ≤ 2*(b:ℝ)*(b+1)/3+11 := by
  have ha : Alphabet {2,b} 2 b b := by
    refine ⟨le_rfl,by simp,by simp,by simp,?_,?_⟩
    · intro a he
      simp only [mem_insert,mem_singleton] at he
      omega
    · intro a he
      simp only [mem_insert,mem_singleton] at he
      rcases he with rfl|rfl
      · have h : rate 2 2 = 2 := by norm_num [rate]
        rw [h]
        exact rate_low le_rfl (by omega)
      exact le_rfl
  have hh := prefix_window R hb ha
  have hr := pair_rate hb
  constructor <;> linarith only [hh.1,hh.2,hr.1,hr.2]

/-- Adding only doubling to a single large multiplier produces a
linear increase in the all-prefix cost. -/
theorem doubling_cost (hb : 5 ≤ b) :
    ((b:ℝ)-154)/3 ≤ (H R {2,b} b:ℝ) - H S {b} b ∧
      (H R {2,b} b:ℝ) - H S {b} b ≤ ((b:ℝ)+152)/3 := by
  have h := pair_window R hb
  have h' := single_window S hb
  constructor <;> linarith only [h.1,h.2,h'.1,h'.2]

end Factor.Scalar

end
end TwoPrimeWindows.Returns
