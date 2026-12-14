module
public import TwoPrimeWindows.RegisterBound
public import TwoPrimeWindows.RegisterSize
public import TwoPrimeWindows.RegisterElementary

/-!
# Exact testing thresholds for products of clocks

For d independent cyclic clocks of prime-power sizes, t of them
with at least two digits, the sharp size is d + max(1,t). The upper
bound works for integer-valued rows. Binary rows suffice for equality.
-/
@[expose] public section
noncomputable section
namespace LocalTransfer.Dyadic.Profile.Registers

open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] {p : ℕ} [NeZero p]

/-- Every varying collection has a small witness. Conversely a full
index set of that size can exhibit a first failure with any prescribed
nontrivial fractions having denominator p. -/
structure Sharp (p : ℕ) (G : Type*) [AddCommGroup G] [Fintype G]
    (I : Type*) [Fintype I] : Prop where
  upper : ∀ {κ : Type} {S : Finset κ} {w : κ → G → ℤ}, ¬ Stable S w →
    ∃ T ⊆ S, T.Nonempty ∧ T.card ≤ Fintype.card I ∧ ¬ Stable T w
  attain : ∀ k : I → ℕ, (∀ i, 0 < k i ∧ k i < p) →
    ∃ w : I → G → ℤ, Example p k w

theorem power_kills (p : ℕ) [NeZero p] (e : ι → ℕ) (y : Times p e) :
    p^((∑ i, e i)+1) • y = 0 := by
  funext i
  have ht : e i ≤ ∑ j, e j :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
  change p^((∑ j, e j)+1) • y i = 0
  rw [nsmul_eq_mul,(ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow _ (by omega)),zero_mul]

theorem product_bound (hp : p.Prime) {e : ι → ℕ} {κ : Type*} {S : Finset κ}
    {w : κ → Times p e → ℤ} (hf : ¬ Stable S w) :
    ∃ T ⊆ S, T.Nonempty ∧ T.card ≤ Fintype.card ι + max 1 (Fintype.card (High e)) ∧
      ¬ Stable T w :=
  small hp (power_kills p e) (torsion_first p e) (torsion_second p e).le hf

/-- The repeated case has one position for each clock and one extra
position for each clock with at least two digits. -/
theorem sharp_repeated [Nonempty ι] (hp : p.Prime) (e : ι → ℕ)
    (he : 0 < Fintype.card (High e)) :
    Sharp p (Times p e) (Places e) := by
  constructor
  · intro κ S w hf
    rw [Fintype.card_sum]
    simpa only [max_eq_right (show 1 ≤ Fintype.card (High e) from he)] using product_bound hp hf
  · exact fun _ h => repeated hp he h

private lemma field_torsion (p : ℕ) [NeZero p] (a : ℕ) (h : p ∣ a) :
    torsion a (ZMod p) = p := by
  have he (x : ZMod p) : a • x = 0 := by
    rw [nsmul_eq_mul,(ZMod.natCast_eq_zero_iff _ _).mpr h,zero_mul]
  refine (Nat.card_congr (α := {x : ZMod p // a • x = 0}) (β := ZMod p)
    ⟨Subtype.val,fun x => ⟨x,he x⟩,fun _ => rfl,fun _ => rfl⟩).trans (Nat.card_zmod p)

/-- For d clocks of a single digit the sharp size is d+1. -/
theorem sharp_elementary (ι : Type*) [Fintype ι] [Nonempty ι] (hp : p.Prime) :
    Sharp p (ι → ZMod p) (Option ι) := by
  constructor
  · intro κ S w hf
    have hpow (x : ι → ZMod p) : p^1 • x = 0 := by
      funext i
      change p^1 • x i = 0
      rw [pow_one,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
    have he (a : ℕ) (ha : p ∣ a) : torsion a (ι → ZMod p) = p^(Fintype.card ι) := by
      rw [torsion_pi]
      simp [field_torsion p a ha]
    have h2 : torsion (p^2) (ι → ZMod p) ≤ p^(Fintype.card ι + 0) :=
      (he _ (dvd_pow_self p (by decide : 2 ≠ 0))).le
    rw [Fintype.card_option]
    exact small hp hpow (he _ (dvd_refl p)) h2 hf
  · exact fun _ h => elementary hp h

end LocalTransfer.Dyadic.Profile.Registers
