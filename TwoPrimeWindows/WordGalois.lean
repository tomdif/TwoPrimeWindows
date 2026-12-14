module
public import TwoPrimeWindows.WordWave
public import Mathlib.RingTheory.RootsOfUnity.Minpoly

/-!
# Active frequencies of integer rows are stable under units

Evaluate one integer polynomial at primitive roots related by a
coprime power. Their minimal polynomials coincide. This is the
arithmetic input beyond character orthogonality.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Words

open Finset Polynomial
open scoped Classical

variable {K : Type*} [Field K] {ι : Type*} {S T : Finset ι} {n : ℕ}
  {F : ι → ℕ → K} {C : ι → ℕ → K} {G : ι → ℕ → ℕ → K}
  {i : ι} {z : K}

variable [CharZero K]

theorem eval_unit_zero (hn : 0 < n) (hz : IsPrimitiveRoot z n) (P : ℤ[X])
    {u : ℕ} (hu : u.Coprime n) (he : aeval (z^u) P = 0) : aeval z P = 0 := by
  have hd := minpoly.isIntegrallyClosed_dvd
    ((hz.pow_of_coprime u hu).isIntegral hn) he
  rw [← hz.minpoly_eq_pow_coprime hu] at hd
  obtain ⟨Q,rfl⟩ := hd
  rw [map_mul,minpoly.aeval,zero_mul]

/-- Lifting the values of each row to the characteristic-zero field. -/
def liftRows (K : Type*) [Field K] (w : ι → ℕ → ℤ) (i : ι) (t : ℕ) : K := w i t

theorem unit_active (hn : 0 < n) (hz : IsPrimitiveRoot z n) (w : ℕ → ℤ) (k : ℕ)
    (ha : coeff n z (fun a => (w a:K)) k ≠ 0) {u : ℕ} (hu : u.Coprime n) :
    coeff n z (fun a => (w a:K)) (k*u) ≠ 0 := by
  let P : ℤ[X] := ∑ a ∈ range n, X^((n-1)*k*a) * Polynomial.C (w a)
  have he (v : ℕ) :
      aeval (z^v) P = coeff n z (fun a => (w a:K)) (k*v) := by
    unfold P coeff
    rw [map_sum]
    apply sum_congr rfl
    intro a _
    rw [map_mul,aeval_X_pow,aeval_C,← pow_mul,wave]
    rw [show v*((n-1)*k*a) = (n-1)*(k*v)*a by ring]
    simp
  intro h
  have hv := eval_unit_zero hn hz P hu ((he u).trans h)
  have hx := he 1
  rw [pow_one,mul_one] at hx
  exact ha (hx.symm.trans hv)

end LocalTransfer.Dyadic.Profile.Words
