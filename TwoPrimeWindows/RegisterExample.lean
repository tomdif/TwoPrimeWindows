module
public import TwoPrimeWindows.RegisterCycle
public import TwoPrimeWindows.RegisterOrder
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Sharpness with prescribed row sizes on repeated clocks

The output includes binary values, variation on the full family, and
the exact joint count for every proper subfamily at every shift.
-/
@[expose] public section
noncomputable section
namespace LocalTransfer.Dyadic.Profile.Registers

open Finset
open scoped Classical

open LocalTransfer.Dyadic.Profile.Registers.Cycle

variable {G : Type*} [AddCommGroup G] [Fintype G]
  {ι : Type*} [Fintype ι] {p : ℕ} {k : ι → ℕ}

structure Example (p : ℕ) (k : ι → ℕ) (w : ι → G → ℤ) : Prop where
  binary : ∀ i x, w i x = 0 ∨ w i x = 1
  varies : ¬ Stable univ w
  exact_count : ∀ S : Finset ι, S ≠ univ → ∀ a,
    (p:ℤ)^S.card * corrInt S w a = (Fintype.card G:ℤ) * ∏ i ∈ S, (k i : ℤ)

theorem Example.first {w : ι → G → ℤ} (h : Example p k w) (hp : 0 < p) :
    ¬ Stable univ w ∧ ∀ S ⊂ univ, Stable S w := by
  refine ⟨h.varies, fun S hs a b => ?_⟩
  have he : (p:ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  exact mul_left_cancel₀ (pow_ne_zero S.card he)
    ((h.exact_count S hs.ne a).trans (h.exact_count S hs.ne b).symm)

omit [Fintype ι] in
private lemma indivisible (hp : p.Prime) (hk : ∀ i, 0 < k i ∧ k i < p)
    (S : Finset ι) : ¬ p ∣ ∏ i ∈ S, k i := by
  induction S using Finset.induction_on with
  | empty => simpa using hp.not_dvd_one
  | @insert i S hi ih =>
    rw [prod_insert hi]
    intro h
    exact (hp.dvd_mul.mp h).elim
      (fun he => (hk i).2.not_ge (Nat.le_of_dvd (hk i).1 he)) ih

variable [NeZero p]

theorem realize (hp : p.Prime) (hi : 2 ≤ Fintype.card ι) (hk : ∀ i, 0 < k i ∧ k i < p)
    {ρ : Equiv.Perm ι} {d : ι → G → ZMod p} (hρ : Connected ρ) (hd : Carries ρ d)
    (ha : Function.Surjective (fun x i => d i x)) :
    ∃ f : ι → ZMod p → ℤ, Example p k (words ρ d f) := by
  obtain ⟨m,hm⟩ := hd.of_onto ha
  have hs (i : ι) : ∃ s : Finset (ZMod p), s.card = k i := by
    obtain ⟨s,_,he⟩ := exists_subset_card_eq
      (s := univ (α := ZMod p)) (n := k i) (by rw [card_univ,ZMod.card]; exact (hk i).2.le)
    exact ⟨s,he⟩
  choose E he using hs
  let f := fun i x => if x ∈ E i then (1:ℤ) else 0
  have hw (i : ι) : (∑ x, f i x) = (k i:ℤ) := by
    unfold f
    rw [← sum_filter]
    simp [he]
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨j⟩ := hne
  have hj : ({j} : Finset ι) ≠ univ := by
    intro h
    have hj := congrArg Finset.card h
    rw [card_singleton,card_univ] at hj
    omega
  have hu : ¬ (Fintype.card (ZMod p):ℤ) ∣ ∏ i, ∑ x, f i x := by
    simp only [hw,ZMod.card,← Nat.cast_prod,Int.natCast_dvd_natCast]
    exact indivisible hp hk univ
  refine ⟨f,?_,(LocalTransfer.Dyadic.Profile.Registers.Cycle.first hρ hd hm f j hj hu).1,?_⟩
  · intro i x
    unfold words f
    split <;> simp
  · exact fun S ht a => by simpa only [hw,ZMod.card] using factor hρ hd hm f ht a

/-- Split every cyclic factor of order at least p squared. -/
theorem repeated [Nonempty ι] (hp : p.Prime) {e : ι → ℕ}
    (he : 0 < Fintype.card (High e)) {K : Places e → ℕ}
    (hk : ∀ i, 0 < K i ∧ K i < p) :
    ∃ w : Places e → Times p e → ℤ, Example p K w := by
  obtain ⟨ρ,hρ⟩ := exists_cycle ι
  have hi : 2 ≤ Fintype.card (Places e) := by
    rw [Fintype.card_sum]
    have := Fintype.card_pos (α := ι)
    omega
  obtain ⟨f,hf⟩ := realize hp hi hk (connected hρ e) (carries ρ e) (onto e)
  exact ⟨_,hf⟩

end LocalTransfer.Dyadic.Profile.Registers
