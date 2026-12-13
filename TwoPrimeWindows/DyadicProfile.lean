module
public import TwoPrimeWindows.DyadicRow

/-! # Sparse two-prime test for one global integer -/
@[expose] public section
namespace LocalTransfer.Dyadic

namespace Profile
variable {x : Profile} {a : ℤ}

def sparse (x : Profile) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ≠ 2 → ∀ k : ℕ, ∃ j ≥ k, x.row (p^j)

lemma dyadic_restriction {d : ℕ} (hd : 0<d)
    (h : ∀ i, x.represents (2^i*d) a) :
    ∀ i : ℕ, x.represents (2^i) a :=
  fun i => (h i).down (by positivity) (by positivity) (dvd_mul_right _ _)

theorem from_prime_powers
    (h : ∀ p k : ℕ, Nat.Prime p → x.represents (p^k) a) : x.ordinary a := by
  intro n hn
  unfold represents
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast,
    Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hd
  have h₁ := h p k hp
  have h₂ := x.agree (pow_pos hp.pos k) hn hd
  have he : ((p^k:ℕ):ℤ) ∣ a - x.value n :=
    by simpa using dvd_sub h₁ h₂
  simpa using Int.natAbs_dvd_natAbs.mpr he

theorem sparse_iff : x.sparse ↔ ∃ a : ℤ, x.ordinary a := by
  constructor
  · intro h
    obtain ⟨r,_,hr⟩ := h 3 Nat.prime_three (by decide) 0
    obtain ⟨a,ha⟩ := hr.propagate
    have hc := dyadic_restriction (by positivity) ha
    refine ⟨a, from_prime_powers (x:=x) ?_⟩
    intro p k hp
    by_cases he : p=2
    · subst p
      exact hc k
    · obtain ⟨j,hk,hj⟩ := h p hp he k
      obtain ⟨b,hb⟩ := hj.propagate
      have hu := agree_dyadic hc (dyadic_restriction (pow_pos hp.pos j) hb)
      rw [hu]
      have hz : x.represents (p^j) b := by simpa using hb 0
      exact hz.down (pow_pos hp.pos k) (pow_pos hp.pos j) (pow_dvd_pow p hk)
  · rintro ⟨a,h⟩ p hp _ k
    refine ⟨k,le_rfl,(row.iff_lift (pow_pos hp.pos k)).mpr ⟨a,?_⟩⟩
    exact fun i => h _ (mul_pos (by positivity) (pow_pos hp.pos k))

theorem sparse_unique : x.sparse ↔ ∃! a : ℤ, x.ordinary a := by
  rw [sparse_iff]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,ha,fun b hb =>
      agree_dyadic (x:=x) (fun i => hb _ (by positivity)) (fun i => ha _ (by positivity))⟩
  · rintro ⟨a,ha,_⟩
    exact ⟨a,ha⟩

/-- One bad odd prime, every sufficiently high p-power, and arbitrarily
    large powers of two on each of these rows. -/
theorem escape (h : ¬∃ a : ℤ, x.ordinary a) :
    ∃ p : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ ∃ k, ∀ j ≥ k, ∀ I, ∃ i ≥ I,
      ∀ a : ℤ, x.represents (2^i*p^j) a → 2^i*p^j ≤ 3*a.natAbs := by
  have hh := mt sparse_iff.mp h
  unfold sparse row inArc at hh
  push Not at hh
  exact hh

end Profile
end LocalTransfer.Dyadic
