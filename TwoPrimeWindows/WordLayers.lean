module
public import TwoPrimeWindows.WordWitness
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-!
# Prime-power frequencies and the row mass

Every missing prime-power frequency removes a cyclotomic factor
from the integer row polynomial. Evaluation at one pays a factor
of the prime each time. This is the period argument of Zhang,
Shum and Wong.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Words

open Finset Polynomial
open scoped Classical

variable {K : Type*} [Field K] {ι : Type*} {S T : Finset ι} {n : ℕ}
  {F : ι → ℕ → K} {C : ι → ℕ → K} {G : ι → ℕ → ℕ → K}
  {i : ι} {z : K}

variable [CharZero K] {p : ℕ}

/-- Missing distinct prime powers force divisibility at one. -/
theorem pay (hp : p.Prime) {D : Finset ℕ} (f : ℕ → K) (P : ℤ[X])
    (hr : ∀ j ∈ D, IsPrimitiveRoot (f j) (p^(j+1)))
    (hz : ∀ j ∈ D, aeval (f j) P = 0) :
    (p:ℤ)^D.card ∣ P.eval 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  induction D using Finset.induction_on generalizing P with
  | empty => simp
  | @insert i D hi ih =>
    have hu := hr i (mem_insert_self ..)
    have hn : 0 < p^(i+1) := Nat.pow_pos hp.pos
    have hd := minpoly.isIntegrallyClosed_dvd (hu.isIntegral hn) (hz i (mem_insert_self ..))
    rw [← cyclotomic_eq_minpoly hu hn] at hd
    obtain ⟨Q,rfl⟩ := hd
    have he (j : ℕ) (hj : j ∈ D) : aeval (f j) Q = 0 := by
      have hj' : j ∈ insert i D := mem_insert_of_mem hj
      have hh := hz j hj'
      rw [map_mul] at hh
      refine (mul_eq_zero.mp hh).resolve_left (fun h => ?_)
      rw [aeval_def,eval₂_eq_eval_map,map_cyclotomic,← IsRoot.def,
        isRoot_cyclotomic_iff_charZero hn] at h
      have hpow := h.unique (hr j hj')
      have hij := Nat.pow_right_injective hp.two_le hpow
      exact hi ((show j = i by omega) ▸ hj)
    have ht := ih Q (fun j hj => hr j (mem_insert_of_mem hj)) he
    rw [card_insert_of_notMem hi,pow_succ',eval_mul,eval_one_cyclotomic_prime_pow]
    exact mul_dvd_mul (dvd_refl _) ht

noncomputable def rowPoly (n : ℕ) (w : ℕ → ℤ) : ℤ[X] :=
  ∑ a ∈ range n, X^a * Polynomial.C (w a)

theorem mass (n : ℕ) (w : ℕ → ℤ) : (rowPoly n w).eval 1 = ∑ t ∈ range n, w t := by
  simp [rowPoly,eval_finsetSum]

omit [CharZero K] in
theorem coeff_poly (z : K) (n : ℕ) (w : ℕ → ℤ) (k : ℕ) :
    coeff n z (fun a => (w a:K)) k = aeval ((z^(n-1))^k) (rowPoly n w) := by
  simp [coeff,rowPoly,wave,pow_mul]

lemma minus_one (hn : 0 < n) : (n-1).Coprime n :=
  (Nat.coprime_self_sub_left hn).mpr (Nat.coprime_one_left _)

theorem places (hn : 0 < n) (hz : IsPrimitiveRoot z n) (hp : p.Prime) (w : ℕ → ℤ)
    {D : Finset ℕ} (hle : ∀ j ∈ D, j < n.factorization p)
    (he : ∀ j ∈ D, coeff n z (fun a => (w a:K)) (n / p^(j+1)) = 0) :
    (p:ℤ)^D.card ∣ ∑ t ∈ range n, w t := by
  let f := fun j => (z^(n-1))^(n / p^(j+1))
  rw [← mass]
  apply pay hp f
  · intro j hj
    have hd := (hp.pow_dvd_iff_le_factorization hn.ne').mpr (hle j hj : j+1 ≤ _)
    have hu : 0 < p^(j+1) := Nat.pow_pos hp.pos
    have ha := (hz.pow_of_coprime _ (minus_one hn)).pow_of_dvd
      (Nat.div_pos (Nat.le_of_dvd hn hd) hu).ne' (Nat.div_dvd_of_dvd hd)
    rw [Nat.div_div_self hd hn.ne'] at ha
    exact ha
  · intro j hj
    exact (coeff_poly z n w _).symm.trans (he j hj)

end LocalTransfer.Dyadic.Profile.Words
