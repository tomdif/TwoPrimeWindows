module
public import TwoPrimeWindows.FactorLower

/-!
# Sharp leading costs for one length and for all prefixes

The extrema allow three different sets of intermediate points.
Their leading constants agree, uniformly over the set of permitted
multipliers. The coefficient can change when the length is unknown.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

variable {b h l n : ℕ} {A : Finset ℕ} {x : ℕ → Fin 1 → ℝ} {P : Finset ℕ}

inductive Rule
  | endpoints
  | divisors
  | modular

def Works (R : Rule) (o : Orbit x b) (n : ℕ) (P : Finset ℕ) : Prop :=
  match R with
  | .endpoints => Endpoints x n P
  | .divisors => Divisors o n P
  | .modular => Robust x b n P

variable (R : Rule)

lemma robust_works (o : Orbit x b) (h : Robust x b n P) : Works R o n P := by
  cases R
  · exact (h.divisors o).endpoints o
  · exact h.divisors o
  exact h

lemma works_endpoints {o : Orbit x b} (h : Works R o n P) : Endpoints x n P := by
  cases R
  · exact h
  · exact Divisors.endpoints o h
  exact (Robust.divisors o h).endpoints o

def Fixed (R : Rule) (A : Finset ℕ) (b m : ℕ) : Prop :=
  ∀ (x : ℕ → Fin 1 → ℝ) (o : Orbit x b), (∀ j, o.scale j ∈ A) → ∀ n,
    ∃ P : Finset ℕ, P.card ≤ m ∧ Works R o n P

def Prefix (R : Rule) (A : Finset ℕ) (b m : ℕ) : Prop :=
  ∀ (x : ℕ → Fin 1 → ℝ) (o : Orbit x b), (∀ j, o.scale j ∈ A) →
    ∃ P : Finset ℕ, P.card ≤ m ∧ ∀ n, Works R o n P

lemma prefix_exists (A : Finset ℕ) (b : ℕ) : ∃ m, Prefix R A b m := by
  refine ⟨Factor.bound b 3 1,fun _ o _ => ?_⟩
  obtain ⟨P,hp,hh⟩ := Factor.prefix_completion le_rfl (by decide : 1 ≤ 3) o
  exact ⟨P,hp,fun n => robust_works R o (fun y h => hh y h n)⟩

lemma fixed_exists (A : Finset ℕ) (b : ℕ) : ∃ m, Fixed R A b m := by
  obtain ⟨m,hm⟩ := prefix_exists R A b
  refine ⟨m,fun x o hx n => ?_⟩
  obtain ⟨P,hp,hh⟩ := hm x o hx
  exact ⟨P,hp,hh n⟩

open scoped Classical

/-- The worst optimal budget when the length is specified. -/
def F (R : Rule) (A : Finset ℕ) (b : ℕ) : ℕ := Nat.find (fixed_exists R A b)

/-- The worst optimal budget for all prefixes at once. -/
def H (R : Rule) (A : Finset ℕ) (b : ℕ) : ℕ := Nat.find (prefix_exists R A b)

theorem fixed_cost (hb : 5 ≤ b) (ha : b ∈ A) :
    (2*(b:ℝ)^2-11*b)/3 ≤ (F R A b:ℝ) ∧
      (F R A b:ℝ) ≤ 2*((b:ℝ)*(b+1)/3)+29 := by
  constructor
  · obtain ⟨x,o,hx,ht⟩ := fixed_lower hb
    have hs : Fixed R A b (F R A b) := Nat.find_spec (fixed_exists R A b)
    obtain ⟨P,hp,hh⟩ := hs x o (by intro j; rw [hx]; exact ha) (Cycle.repeatCount b*3)
    exact (ht P (works_endpoints R hh)).trans (by exact_mod_cast hp)
  let M := 2*(unitScale b/3)+29
  have hm : 0 ≤ M := by unfold M unitScale; positivity
  apply (Nat.le_floor_iff hm).mp
  apply Nat.find_min' (fixed_exists R A b)
  intro x o _ n
  obtain ⟨P,_,hc,hh⟩ := fixed_upper hb o n
  exact ⟨P,Nat.le_floor hc,robust_works R o hh⟩

theorem prefix_cost (hb : 5 ≤ b) (s : Alphabet A l h b) :
    rate l h*((b:ℝ)^2/3) - 4*b-8 ≤ (H R A b:ℝ) ∧
      (H R A b:ℝ) ≤ rate l h*((b:ℝ)*(b+1)/3)+b+29 := by
  constructor
  · obtain ⟨x,o,hx,ht⟩ := alphabet_lower hb s
    have hs : Prefix R A b (H R A b) := Nat.find_spec (prefix_exists R A b)
    obtain ⟨P,hp,hh⟩ := hs x o hx
    have hp' : (P.card:ℝ) ≤ H R A b := by exact_mod_cast hp
    linarith only [ht P (fun n _ => works_endpoints R (hh _)),hp']
  let M := rate l h*(unitScale b/3)+b+29
  have hm : 0 ≤ M := by
    have : 0 < rate l h := lt_of_lt_of_le (by norm_num)
      (rate_low s.lo (s.lo.trans (s.bounds h s.best).1))
    unfold M unitScale
    positivity
  apply (Nat.le_floor_iff hm).mp
  apply Nat.find_min' (prefix_exists R A b)
  intro x o hx
  obtain ⟨P,hc,hh⟩ := alphabet_upper hb s o hx
  exact ⟨P,Nat.le_floor hc,fun n => robust_works R o (hh n)⟩

/-- The cost of requiring all prefixes has leading term b²/16 for the
full interval, even if the two sides use different splitting rules. -/
theorem difference (S : Rule) (hb : 5 ≤ b) :
    (b:ℝ)^2/16 - 14*b/3-37 ≤
      (H R (Icc 2 b) b:ℝ) - F S (Icc 2 b) b ∧
    (H R (Icc 2 b) b:ℝ) - F S (Icc 2 b) b ≤ (b:ℝ)^2/16 + 259*b/48+29 := by
  obtain ⟨h₁,h₂⟩ := prefix_cost R hb (full_alphabet hb)
  rw [rate_exact] at h₁ h₂
  obtain ⟨h₃,h₄⟩ := fixed_cost S hb (full_alphabet hb).greatest
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

/-- The numerical cutoff is sufficient. No minimality is asserted. -/
theorem separation (S : Rule) (hb : 82 ≤ b) :
    F S (Icc 2 b) b < H R (Icc 2 b) b := by
  have hp : (82:ℝ) ≤ b := by exact_mod_cast hb
  have hh := (difference R S (by omega : 5 ≤ b)).1
  have h : (F S (Icc 2 b) b:ℝ) < H R (Icc 2 b) b := by nlinarith only [hp,hh]
  exact_mod_cast h

end Factor.Scalar

end
end TwoPrimeWindows.Returns
