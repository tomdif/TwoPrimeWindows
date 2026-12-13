module
public import TwoPrimeWindows.ReturnWide

/-!
# A uniform proportion of simultaneous returns

The cost in the exponent depends on the dimension, the radius and
the bound on the multipliers. There is no dependence on the length
of the orbit. All statements use natural-number cardinalities.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

variable {b d r : ℕ} {x : ℕ → Fin d → ℝ}

/-- Upper bound for the loss in the exponent, in bits. -/
def returnLoss (b r d : ℕ) := 32^4 * returnLength b r d

/-- A linear exponent after fixing some of the choices to zero. -/
def returnDepth (r d : ℕ) := (Scale.exponent r + 6)*d

theorem density_bounds (hd : 1 ≤ d) (hr : 1 ≤ r) (o : Orbit x b) (v : ℕ) :
    (∃ I ⊆ range v, (range v \ I).card + returnDepth r d ≤ returnLoss b r d ∧
      2^I.card < 2^(returnDepth r d) * (returning x r I).card) ∧
    2^v < 2^(returnLoss b r d) * (returning x r (range v)).card := by
  let D := returnDepth r d
  let B := Trig.width r D
  let K := Trig.tensor d B r hr
  let p := Scale.wide (Scale.index b r d) d b D B
  have he : 4*r ≤ 2^(Scale.exponent r) := Nat.le_pow_clog (by decide) _
  have hb : 1 ≤ b := le_trans (by decide : 1 ≤ 2) ((o.lo 0).trans (o.hi 0))
  have hp : 0 < 16*r^4 := Nat.mul_pos (by decide) (Nat.pow_pos hr)
  have fit : Scale.Fits (Scale.index b r d) d b D B :=
    ⟨Scale.index_large ..,hd,hb,Nat.le_mul_of_pos_left _ (by omega : 0 < Scale.exponent r + 6),
      Nat.le_mul_of_pos_left _ hp,Scale.index_room ..⟩
  have hl : K.Localized p.D r := Trig.tensor_localized hd hr he
  have hs : K.Supported p.B := Trig.tensor_supported d B hr
  have h : p.Valid d b := fit.wide_valid
  obtain ⟨W,hc⟩ := fit.capacity.cover h o hs v
  have ht : p.bound d ≤ returnLoss b r d :=
    fit.wide_paid.trans (Nat.mul_le_mul_left _ (Scale.length_le b r hd))
  constructor
  · obtain ⟨I,hi,ha,hr'⟩ := Budget.condition h hc o hs hl hr
    exact ⟨I,hi,ha.trans ht,hr'⟩
  exact (Budget.proportion h hc o hs hl hr).trans_le
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ht))

/-- On a face of bounded codimension containing the empty choice,
the return fraction is greater than 2^(-(ceil(log₂(4r))+6)d). -/
theorem conditional_proportion (hd : 1 ≤ d) (hr : 1 ≤ r) (o : Orbit x b) (v : ℕ) :
    ∃ I ⊆ range v, (range v \ I).card + returnDepth r d ≤ returnLoss b r d ∧
      2^I.card < 2^(returnDepth r d) * (returning x r I).card :=
  (density_bounds hd hr o v).1

/-- A lower bound for the fraction of all 2^v choices, including the
empty choice. The exponent is O(d² log⁴(2d)) for fixed b and r. -/
theorem uniform_proportion (hd : 1 ≤ d) (hr : 1 ≤ r) (o : Orbit x b) (v : ℕ) :
    2^v < 2^(returnLoss b r d) * (returning x r (range v)).card :=
  (density_bounds hd hr o v).2

/-- With m positions beyond the threshold there are at least 2^m
different nonempty returning subsets. -/
theorem many_returns (hd : 1 ≤ d) (hr : 1 ≤ r) (o : Orbit x b)
    {m v : ℕ} (hv : returnLoss b r d + m ≤ v) :
    2^m ≤ ((returning x r (range v)).erase ∅).card := by
  have hh := (Nat.pow_le_pow_right (by decide : 0 < 2) hv).trans_lt
    (uniform_proportion hd hr o v)
  rw [pow_add] at hh
  have hu := lt_of_mul_lt_mul_left' hh
  apply le_trans _ pred_card_le_card_erase
  omega

/-- The count written directly in terms of mixed radix weights.
The positions in two distinct subsets encode two distinct integers. -/
theorem mixed_proportion (hd : 1 ≤ d) (hr : 1 ≤ r) (y : Fin d → ℝ)
    (a : ℕ → ℕ) (ha : ∀ j, 2 ≤ a j) (hb : ∀ j, a j ≤ b) (v : ℕ) :
    2^v < 2^(returnLoss b r d) * ((range v).powerset.filter fun A =>
      ∀ i, circleDist (↑(∑ j ∈ A, ∏ l ∈ range j, a l) * y i) < 1/(r:ℝ)).card := by
  let x : ℕ → Fin d → ℝ := fun j i => ↑(∏ l ∈ range j, a l) * y i
  have o : Orbit x b := by
    refine ⟨a,ha,hb,?_⟩
    intro j i
    simp only [x,prod_range_succ,Nat.cast_mul]
    ring
  simpa only [returning,pointSum,x,Nat.cast_sum,sum_mul] using uniform_proportion hd hr o v

theorem binary_proportion (hd : 1 ≤ d) (hr : 1 ≤ r) (hb : 2 ≤ b)
    (y : Fin d → ℝ) (v : ℕ) :
    2^v < 2^(returnLoss b r d) * ((range v).powerset.filter fun A =>
      ∀ i, circleDist (↑(∑ j ∈ A, b^j) * y i) < 1/(r:ℝ)).card := by
  simpa only [prod_const,card_range] using
    mixed_proportion hd hr y (fun _ => b) (fun _ => hb) (fun _ => le_rfl) v

end
end TwoPrimeWindows.Returns
