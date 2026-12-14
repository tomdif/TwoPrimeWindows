module
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Ring

/-!
# Finite Fourier identities for periodic words

Use natural exponents throughout. The frequency (n-1)k gives the
inverse character to k. Neither direction of the expansion needs
division by the period.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Words

open Finset
open scoped Classical

variable {K : Type*} [Field K] {ι : Type*} {S T : Finset ι} {n : ℕ}
  {F : ι → ℕ → K} {C : ι → ℕ → K} {G : ι → ℕ → ℕ → K}
  {i : ι} {z : K}

/-- Character of frequency k at t. -/
def wave (z : K) (k t : ℕ) : K := z ^ (k*t)

def coeff (n : ℕ) (z : K) (w : ℕ → K) (k : ℕ) : K :=
  ∑ t ∈ range n, wave z ((n-1)*k) t * w t

lemma wave_add (z : K) (k a b : ℕ) :
    wave z k (a+b) = wave z k a * wave z k b := by
  rw [wave,Nat.mul_add,pow_add]
  rfl

lemma wave_period (hz : IsPrimitiveRoot z n) (k t : ℕ) :
    wave z k (n+t) = wave z k t := by
  rw [wave_add,wave,mul_comm k n,pow_mul,hz.pow_eq_one,one_pow,one_mul]

lemma wave_mul (hn : 0 < n) (hz : IsPrimitiveRoot z n) (k t : ℕ) :
    wave z k t * wave z ((n-1)*k) t = 1 := by
  unfold wave
  rw [← pow_add]
  apply (hz.pow_eq_one_iff_dvd _).mpr
  refine ⟨k*t,?_⟩
  calc
    _ = (n-1+1)*(k*t) := by ring
    _ = _ := by rw [Nat.sub_add_cancel hn]

theorem wave_sum (hz : IsPrimitiveRoot z n) (k : ℕ) :
    ∑ t ∈ range n, wave z k t = if n ∣ k then (n:K) else 0 := by
  simp only [wave,pow_mul]
  split
  next h => simp [(hz.pow_eq_one_iff_dvd k).mpr h]
  next h =>
    have hne := sub_ne_zero.mpr (mt (hz.pow_eq_one_iff_dvd k).mp h)
    apply mul_right_cancel₀ hne
    rw [geom_sum_mul,← pow_mul,mul_comm k n,pow_mul,hz.pow_eq_one,one_pow,sub_self,zero_mul]

private lemma match_time (hn : 0 < n) (t a : ℕ) (ha : a < n) :
    n ∣ t + (n-1)*a ↔ t%n = a := by
  have he : a+(n-1)*a ≡ 0 [MOD n] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    refine ⟨a,?_⟩
    calc
      _ = (n-1+1)*a := by ring
      _ = _ := by rw [Nat.sub_add_cancel hn]
  have hm : t + (n-1)*a ≡ 0 [MOD n] ↔ t ≡ a [MOD n] := by
    exact ⟨fun h => (Nat.ModEq.refl _).add_right_cancel (h.trans he.symm),
      fun h => (h.add_right _).trans he⟩
  rw [← Nat.modEq_zero_iff_dvd,hm,Nat.ModEq,Nat.mod_eq_of_lt ha]

theorem synthesize (hn : 0 < n) (hz : IsPrimitiveRoot z n) (w : ℕ → K) (t : ℕ) :
    (n:K)*w (t%n) = ∑ k ∈ range n, coeff n z w k * wave z k t := by
  simp only [coeff,sum_mul]
  rw [sum_comm]
  have he (a : ℕ) (ha : a ∈ range n) :
      (∑ k ∈ range n, wave z ((n-1)*k) a * w a * wave z k t) =
        if t%n = a then (n:K)*w a else 0 := by
    calc
      _ = (∑ k ∈ range n, wave z (t+(n-1)*a) k) * w a := by
        rw [sum_mul]
        apply sum_congr rfl
        intro k _
        unfold wave
        rw [mul_right_comm,← pow_add]
        congr 2
        ring
      _ = _ := by
        simp only [wave_sum hz,match_time hn t a (mem_range.mp ha)]
        split <;> simp
  symm
  refine (sum_congr rfl he).trans ?_
  simp [sum_ite_eq, Nat.mod_lt t hn]

private lemma rotate (f : ℕ → K) (hp : ∀ t, f (n+t) = f t) (a : ℕ) :
    ∑ t ∈ range n, f (a+t) = ∑ t ∈ range n, f t := by
  apply add_left_cancel (a := ∑ t ∈ range a, f t)
  rw [← sum_range_add,add_comm a n,sum_range_add,add_comm]
  exact congrArg (· + ∑ t ∈ range n, f t) (sum_congr rfl fun t _ => hp t)

/-- Express an active character through shifts of the word. -/
theorem isolate (hn : 0 < n) (hz : IsPrimitiveRoot z n) (w : ℕ → K) (k t : ℕ) :
    coeff n z w k * wave z k t =
      ∑ a ∈ range n, wave z ((n-1)*k) a * w ((t+a)%n) := by
  let Q := fun a => wave z ((n-1)*k) a * w (a%n)
  have hp (a : ℕ) : Q (n+a) = Q a := by
    simp only [Q,wave_period hz,Nat.add_mod_left]
  have he : coeff n z w k = ∑ a ∈ range n, Q a :=
    sum_congr rfl fun a ha => by simp only [Q,Nat.mod_eq_of_lt (mem_range.mp ha)]
  rw [he,← rotate Q hp t,mul_comm,mul_sum]
  apply sum_congr rfl
  intro a _
  simp only [Q,wave_add,← mul_assoc,wave_mul hn hz,one_mul]

end LocalTransfer.Dyadic.Profile.Words
