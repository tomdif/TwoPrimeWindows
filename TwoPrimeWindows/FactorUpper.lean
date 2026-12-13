module
public import TwoPrimeWindows.FactorCircle

/-!
# Scalar correction before the word length and intermediate points

The same positions handle every intermediate point satisfying both
frequency bounds. A single length admits a lower uniform budget.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

open Circle

variable {b n : ℕ} {x y : ℕ → Fin 1 → ℝ} {P : Finset ℕ} {ρ C : ℝ}

/-- The correction set can be fixed before choosing any intermediate
point compatible with the two frequency bounds. -/
def Robust (x : ℕ → Fin 1 → ℝ) (b n : ℕ) (P : Finset ℕ) :=
  ∀ y, Between x y b → Completes y 3 (range n) (range n ∩ P)

/-- Only allow actual positive divisors of the original steps. -/
def Divisors (o : Orbit x b) (n : ℕ) (P : Finset ℕ) :=
  ∀ f : ℕ → ℕ, (∀ j, f j ∣ o.scale j) →
    Completes (fun j i => (f j:ℝ)*x j i) 3 (range n) (range n ∩ P)

/-- Only allow the starting or ending point of each step. -/
def Endpoints (x : ℕ → Fin 1 → ℝ) (n : ℕ) (P : Finset ℕ) :=
  ∀ e : ℕ → Prop, ∀ [DecidablePred e],
    Completes (fun j => if e j then x (j+1) else x j) 3 (range n) (range n ∩ P)

lemma Robust.divisors (o : Orbit x b) (h : Robust x b n P) : Divisors o n P := by
  intro f hf
  choose g hg using hf
  exact h _ (split o f g (fun i => (hg i).symm))

lemma Divisors.endpoints (o : Orbit x b) (h : Divisors o n P) : Endpoints x n P := by
  intro e inst
  let f := fun j => if e j then o.scale j else 1
  have hf (j : ℕ) : f j ∣ o.scale j := by unfold f; split <;> simp
  have he : (fun j => if e j then x (j+1) else x j) =
      (fun j i => (f j:ℝ)*x j i) := by
    funext j i
    by_cases hj : e j <;> simp [f,hj,o.step]
  rw [he]
  exact h f hf

lemma target_size (hb : 5 ≤ b) :
    10 ≤ unitScale b/3 ∧ (b:ℝ) ≤ unitScale b/3 := by
  have h : (5:ℝ) ≤ b := by exact_mod_cast hb
  unfold unitScale
  constructor <;> nlinarith

lemma correct (o : Orbit x b)
    (hu : (weights o).light n P (unitScale b/3) ∨ (weights o).heavy n P (unitScale b/3)) :
    Robust x b n P := by
  have hb : 0 < unitScale b := by
    have h : 0 < (b:ℝ) := lt_of_lt_of_le (by norm_num) (base_pos o)
    unfold unitScale
    positivity
  intro y hy
  rcases hu with h|h
  · refine small ?_
    rw [show range n \ (range n ∩ P) = range n \ P by ext; simp]
    apply lt_of_mul_lt_mul_left _ hb.le
    rw [total,mul_sum,← mul_div_assoc,mul_one]
    exact (sum_le_sum (s:=range n \ P) (fun _ hi => upper o hy (h.1 _ hi))).trans_lt h.2
  apply large
  apply lt_of_mul_lt_mul_left _ hb.le
  rw [total,mul_sum,← mul_div_assoc,mul_one,inter_comm]
  exact lt_of_lt_of_le h (sum_le_sum fun j _ => lower o hy j)

/-- When the final length is given, two positions per unit of
normalized weight suffice up to an absolute additive constant. -/
theorem fixed_upper (hb : 5 ≤ b) (o : Orbit x b) (n : ℕ) :
    ∃ P ⊆ range n, (P.card:ℝ) ≤ 2*(unitScale b/3) + 29 ∧ Robust x b n P := by
  obtain ⟨P,hp,hc,hh⟩ := (weights o).fixed_mask n (target_size hb).1
  exact ⟨P,hp,hc,correct o hh⟩

lemma from_masks (o : Orbit x b) {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ n, ∃ P ⊆ range n, (P.card:ℝ) ≤ M ∧ ∀ v ≤ n,
      (weights o).light v P (unitScale b/3) ∨ (weights o).heavy v P (unitScale b/3)) :
    ∃ P : Finset ℕ, (P.card:ℝ) ≤ M ∧ ∀ n, Robust x b n P := by
  have hh : ∀ n, ∃ P : Finset ℕ, P.card ≤ ⌊M⌋₊ ∧ ∀ v ≤ n, Robust x b v P := by
    intro n
    obtain ⟨P,_,hc,hu⟩ := h n
    exact ⟨P,Nat.le_floor hc,fun v hv => correct o (hu v hv)⟩
  choose S hs hw using hh
  obtain ⟨P,hp,ha⟩ := frequent_restrictions hs
  refine ⟨P,(Nat.le_floor_iff hm).mp hp,fun n y hy => ?_⟩
  obtain ⟨v,hv,he⟩ := ha n
  rw [← he]
  exact hw v n hv y hy

theorem prefix_rate (hb : 5 ≤ b) (o : Orbit x b) (r : Weights.Rate o.scale ρ C) :
    ∃ P : Finset ℕ, (P.card:ℝ) ≤ C*(unitScale b/3) + b + 29 ∧ ∀ n, Robust x b n P := by
  have : 0 ≤ C := by linarith only [r.low]
  exact from_masks o (by unfold unitScale; positivity)
    (fun n => (weights o).prefix_mask r n (target_size hb).1 (target_size hb).2)

/-- A common set valid for every prefix of the infinite orbit. -/
theorem prefix_upper (hb : 5 ≤ b) (o : Orbit x b) :
    ∃ P : Finset ℕ, (P.card:ℝ) ≤ 35/16*(unitScale b/3) + b + 29 ∧
      ∀ n, Robust x b n P :=
  prefix_rate hb o (Weights.universal o.scale o.lo)

end Factor.Scalar

end
end TwoPrimeWindows.Returns
