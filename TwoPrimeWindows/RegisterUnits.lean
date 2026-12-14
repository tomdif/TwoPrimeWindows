module
public import TwoPrimeWindows.RegisterModes
public import TwoPrimeWindows.WordGalois
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# The unit orbit of a Fourier coefficient

Use an integer polynomial in one common root of unity. An integer
coefficient prime to p acts through a unit modulo the group exponent.
-/
@[expose] public section
noncomputable section
namespace LocalTransfer.Dyadic.Profile.Registers

open Finset
open scoped Classical

open Polynomial
variable {G : Type*} [AddCommGroup G] {n p e : ℕ}

lemma dual_exponent (h : ∀ x : G, n • x = 0) (k : AddChar G ℂ) :
    n • k = 0 := by
  ext x
  rw [AddChar.nsmul_apply,← AddChar.map_nsmul_eq_pow,h,
    AddChar.map_zero_eq_one,AddChar.zero_apply]

theorem coeff_coprime [Fintype G] (hn : 0 < n) (h : ∀ x : G, n • x = 0)
    (w : G → ℤ) (k : AddChar G ℂ)
    (ha : coeff (fun x => (w x : ℂ)) k ≠ 0) {u : ℕ} (hu : u.Coprime n) :
    coeff (fun x => (w x : ℂ)) (u • k) ≠ 0 := by
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ n
  have hh (x : G) : ∃ j < n, z^j = k (-x) :=
    hz.eq_pow_of_pow_eq_one (by rw [← AddChar.map_nsmul_eq_pow,h,AddChar.map_zero_eq_one])
  choose j _ hj using hh
  let P : ℤ[X] := ∑ x : G, X^(j x) * Polynomial.C (w x)
  have he (v : ℕ) : aeval (z^v) P = coeff (fun x => (w x : ℂ)) (v • k) := by
    unfold P coeff
    rw [map_sum]
    apply sum_congr rfl
    intro x _
    rw [map_mul,aeval_X_pow,aeval_C,← pow_mul,mul_comm v, pow_mul,hj,
      AddChar.nsmul_apply,mul_comm]
    simp
  intro huv
  have hzero := Words.eval_unit_zero hn hz P hu ((he u).trans huv)
  have h1 := he 1
  rw [pow_one,one_smul] at h1
  exact ha (h1.symm.trans hzero)

private lemma representative (hp : p.Prime) {z : ℤ} (hz : ¬ (p:ℤ) ∣ z) (e : ℕ) :
    ∃ v : ℕ, v.Coprime (p^(e+1)) ∧ ∃ a : ℤ, z = (v:ℤ) + a*(p^(e+1):ℕ) := by
  let n := p^(e+1)
  have hn : 0 < n := pow_pos hp.pos _
  let v := (z % n).toNat
  have hv : (v:ℤ) = z % n := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have he : z = (v:ℤ)+(z/n)*(n:ℤ) := by
    rw [hv,mul_comm]
    exact (Int.emod_add_mul_ediv _ _).symm
  refine ⟨v, Nat.Coprime.pow_right _ (Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr ?_)),
    z/n,he⟩
  intro hd
  apply hz
  rw [he]
  exact dvd_add (Int.natCast_dvd_natCast.mpr hd)
    (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (dvd_pow_self _ (by omega))) _)

private lemma same_action {A : Type*} [AddCommGroup A] {m : ℕ} (k : A)
    (hk : m • k = 0) (u : ℕ) (a : ℤ) : ((u:ℤ) + a*m) • k = u • k := by
  rw [add_smul,mul_smul,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,
    hk,smul_zero,add_zero]

theorem coeff_unit [Fintype G] (hp : p.Prime) (hexp : ∀ y : G, p^e • y = 0)
    (w : G → ℤ) (k : AddChar G ℂ) (ha : coeff (fun x => (w x : ℂ)) k ≠ 0)
    {z : ℤ} (hz : ¬ (p:ℤ) ∣ z) :
    coeff (fun x => (w x : ℂ)) (z • k) ≠ 0 := by
  obtain ⟨u,hu,a,rfl⟩ := representative hp hz e
  have he (y : G) : p^(e+1) • y = 0 := by rw [pow_succ',mul_smul,hexp,smul_zero]
  rw [same_action k (dual_exponent he k)]
  exact coeff_coprime (pow_pos hp.pos _) he w k ha hu

end LocalTransfer.Dyadic.Profile.Registers
