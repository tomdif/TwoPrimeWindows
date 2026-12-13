module
public import TwoPrimeWindows.CostInsertions
public import TwoPrimeWindows.CostRecovery
public import TwoPrimeWindows.PairedSharp

/-!
# A sharp recovery example with no late cuts

We insert tests into the two-chain construction. These added tests
are redundant for recognition. They remove all sufficiently late
cuts without changing the order of the cost or the time needed to
recover at least one original residue.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Cost

open Finset _root_.LocalTransfer.Dyadic.Profile.Tree
open scoped Classical

namespace Insertions

variable {B C s M : ℕ} {Q : Set ℕ} {f : ℕ → ℕ} {a : ℤ}

lemma Added.cofinal (h : Added Q C B f) (hq : Cofinal Q) :
    Cofinal (enlarged Q f) := by
  intro m hm
  obtain ⟨Y,hY⟩ := hq m hm
  refine ⟨max Y (scale B m+1),fun q ht hx => ?_⟩
  obtain ⟨hl,hu⟩ := max_le_iff.mp hx
  rcases ht with ht|⟨i,rfl⟩
  · exact hY q ht hl
  have hi : m ≤ i := by
    by_contra! hn
    exact (show scale B m < f i from hu).not_ge
      ((h.height i).2.trans ((scales h.start).monotone hn))
  exact dvd_trans (dvd_mul_of_dvd_right (Nat.dvd_factorial hm hi) C) (h.step i).keeps

lemma Added.isolated (h : Added Q C B f) (ha : Isolated s Q a M)
    (hb : s*a.natAbs ≤ B) : Isolated s (enlarged Q f) a M := by
  refine ⟨ha.pos,?_,fun b he hd => ha.unique b (fun q hq => he _ (.inl hq)) hd⟩
  rintro q (ht|⟨i,rfl⟩)
  · exact ha.pass _ ht
  exact ⟨a,by simp,by simpa using hb.trans (h.height i).1.le⟩

lemma Added.recognizes (h : Added Q C B f) (pos : ∀ q ∈ Q, 0 < q)
    (hr : ∀ x : Profile, EventuallyOutside s Q x ↔ ∃ a, x.ordinary a) (x : Profile) :
    EventuallyOutside s (enlarged Q f) x ↔ ∃ a, x.ordinary a := by
  constructor
  · rintro ⟨Y,hY⟩
    exact (hr x).mp ⟨Y,fun q hq he => hY _ (.inl hq) he⟩
  rintro ⟨z,hz⟩
  exact ordinary_pass hz (h.positive pos)

open Paired

/-- An order-sharp schedule with a recovered residue in every sufficiently
late square interval, cofinal divisibility, and only finitely many cuts. -/
theorem without_cuts (hs : 3 ≤ s) :
    ∃ (Q : Set ℕ) (a : ℤ) (M : ℕ), (∀ q ∈ Q, 0 < q) ∧ Cofinal Q ∧
      Isolated s Q a M ∧ PowerReads s Q a M 2 ∧ (∃ Z, ∀ p ≥ Z, ¬ Cut Q p) ∧
      (∀ x : Profile, EventuallyOutside s Q x ↔ ∃ z, x.ordinary z) ∧
      ∀ X : ℕ, 0 < X → ∀ k : ℕ, 0 < k → X < s^(2^k) →
        s^count Q X ≤ s^((4*fee s (depth s)+2)*k)*X := by
  obtain ⟨Q,pos,hq,hc,hr,he⟩ := power_schedule hs
  have hr' : Rigid s Q := fun x hx => (hr x).mp ⟨0,fun q hq _ => hx q hq⟩
  obtain ⟨a,M,ha⟩ := isolation pos hr'
  obtain ⟨C,B,f,hb,h⟩ := build hc (max s (s*a.natAbs))
  obtain ⟨hb₁,hb₂⟩ := max_le_iff.mp hb
  refine ⟨enlarged Q f,a,M,h.positive pos,h.cofinal hq,h.isolated ha hb₂,
    (hc.reads ha pos hr').more (subset ..),⟨_,h.no_cut⟩,h.recognizes pos hr,
    fun X hx k hk ht => ?_⟩
  calc
    _ ≤ s^(count Q X+k) := Nat.pow_le_pow_right (by omega) (h.price hb₁ ht)
    _ = s^count Q X*s^k := pow_add ..
    _ ≤ s^((4*fee s (depth s)+1)*k)*X*s^k := Nat.mul_le_mul_right _ (he X hx k hk ht)
    _ = _ := by
      rw [show (4*fee s (depth s)+2)*k=(4*fee s (depth s)+1)*k+k by ring,pow_add]
      ring

end Insertions

end LocalTransfer.Dyadic.Profile.Cost
