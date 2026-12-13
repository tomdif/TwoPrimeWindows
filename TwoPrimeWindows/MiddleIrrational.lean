module
public import TwoPrimeWindows.MiddleSignals

/-! # No rational diagonal has arbitrarily late rapidly separated jumps -/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile

def rational_on (x : Profile) (B : ℕ) : Prop :=
  ∃ (d : ℕ) (z : ℤ), 0 < d ∧ ∀ j : ℕ, ((B^j:ℕ):ℤ) ∣ d * x.value (B^j) - z

lemma rational_at {x : Profile} {n d : ℕ} {z u : ℤ}
    (hx : x.represents n u) (h : (n:ℤ) ∣ d * x.value n - z) :
    (n:ℤ) ∣ d * u - z := by
  have H := dvd_add (dvd_mul_of_dvd_right hx (d:ℤ)) h
  rwa [mul_sub,sub_add_sub_cancel] at H

namespace Signals
variable {x : Profile} {s : ℕ → Bool} {B C : ℕ} (hb : 3*C ≤ B) (hc : 0<C)
    (hx : ∀ j, x.represents (q s B C j) (a s B C j))

include hb hc hx

lemma vanishing {d : ℕ} {z : ℤ} {j : ℕ}
    (hr : ∀ i : ℕ, ((B^i:ℕ):ℤ) ∣ d * x.value (B^i) - z)
    (hj : d*C+z.natAbs ≤ j) :
    (d:ℤ) * a s B C (j+1) = z := by
  have hB : 0<B := by omega
  have hp : x.represents (B^grid (j+1)) (a s B C (j+1)) :=
    (hx (j+1)).down (by positivity) (by unfold q; positivity)
      (dvd_trans (pow_dvd_pow B (band s (j+1)).1) (dvd_mul_left _ _))
  have he := rational_at hp (hr _)
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs he
  rw [Int.natAbs_natCast]
  have hk : d*C+z.natAbs < B^(j+1) := by
    have t := Nat.pow_le_pow_left (show 2 ≤ B by omega) (j+1)
    exact lt_of_le_of_lt hj (lt_of_lt_of_le ((Nat.lt_succ_self j).trans (show j+1 < 2^(j+1) from Nat.lt_two_pow_self)) t)
  calc
    _ ≤ ((d:ℤ)*a s B C (j+1)).natAbs+z.natAbs := Int.natAbs_sub_le _ _
    _ ≤ d*(C*B^atRow s j) + z.natAbs*B^atRow s j := by
      rw [Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (short_after s hb hc j).le)
        (Nat.le_mul_of_pos_right _ (by positivity))
    _ = B^atRow s j*(d*C+z.natAbs) := by ring
    _ < B^atRow s j*B^(j+1) := Nat.mul_lt_mul_of_pos_left hk (by positivity)
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right hB (jump_gap s j)

lemma not_rational : ¬x.rational_on B := by
  rintro ⟨d,z,hd,hr⟩
  let j := d*C+z.natAbs
  have hv : a s B C (j+1+1) = a s B C (j+1) :=
    mul_left_cancel₀ (show (d:ℤ) ≠ 0 by omega)
      ((vanishing hb hc hx (j:=j+1) hr (by unfold j;omega)).trans
        (vanishing hb hc hx (j:=j) hr le_rfl).symm)
  have h := (jumps s B C (j+1)).2
  have hB : 0<B := by omega
  have hp : 0<q s B C (j+1) := by unfold q; positivity
  rw [hv,sub_self] at h
  omega

end Signals

theorem common.rational {B : ℕ} {x : Profile} {z : ℤ} (h : x.common B z) :
    x.rational_on B := by
  refine ⟨1,z,by decide,fun i => ?_⟩
  simpa using dvd_neg.mpr (h i)

#print axioms Signals.not_rational
end LocalTransfer.Dyadic.Profile
