module
public import TwoPrimeWindows.TreeDetector

/-!
# An ordinary block using the inverse of s-1

The ratio is ((s-2)s^d+1)/(s-1). Its product over successively
doubled lengths supplies the weights of the detector.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Tree

open Radix
variable {s d A Q R : ℕ} {a b : ℤ}

lemma ratio_int (hs : 3 ≤ s) (d : ℕ) :
    (ratio s d:ℤ) = ((s:ℤ)-2)*(Radix.sum s d:ℤ)+1 := by
  unfold ratio
  rw [Int.natCast_add, Int.natCast_mul,Int.natCast_sub (by omega)]
  norm_num

lemma ratio_sum (hs : 3 ≤ s) (d : ℕ) :
    Radix.sum s d + ratio s d = s^d := by
  have hx : (Radix.sum s d:ℤ)+ratio s d=(s:ℤ)^d := by
    rw [ratio_int hs]
    linarith only [Radix.identity s d]
  exact_mod_cast hx

lemma ratio_lt_le (hs : 3 ≤ s) (d : ℕ) :
    s^d < ratio s (d+1) ∧ ratio s (d+1) ≤ s^(d+1) := by
  have h := ratio_sum hs (d+1)
  refine ⟨?_,by omega⟩
  unfold ratio
  rw [Radix.sum]
  have he := Nat.le_mul_of_pos_left (s^d+Radix.sum s d) (show 0 < s-2 by omega)
  omega

lemma ratio_half (hs : 3 ≤ s) (d : ℕ) : s^d < 2*ratio s d := by
  have h := ratio_sum hs d
  have he := Nat.le_mul_of_pos_left (Radix.sum s d) (show 0 < s-2 by omega)
  unfold ratio at *
  omega

lemma unique (hs : 3 ≤ s) (hp : 0<A) (hQ : Q=ratio s d*A)
    (ht : test s Q d b) (hb : 0 ≤ b) (hu : b ≤ Q)
    (ha : -(A:ℤ) < (s:ℤ)^d*a) (ha' : (s:ℤ)^d*a < A)
    (hz : (A:ℤ) ∣ b-a) : (Q:ℤ) ∣ b-a := by
  have hq : 0<Q := hQ.symm ▸ Nat.mul_pos (ratio_pos ..) hp
  obtain ⟨u,h0,h1,hl,hh⟩ := digits hs hq ht hb hu
  obtain ⟨n,hn⟩ := hz
  have he : ((s:ℤ)-1)*ratio s d = 1+((s:ℤ)-2)*(s:ℤ)^d := by
    have hx := congrArg (fun u : ℕ => (u:ℤ)) (ratio_id hs d)
    simpa only [Int.natCast_mul,Int.natCast_pow,Int.natCast_add,
      Int.natCast_sub (show 1 ≤ s by omega),Int.natCast_sub (show 2 ≤ s by omega),
      Int.natCast_one,Nat.cast_ofNat] using hx
  have h₂ : (Radix.sum s d:ℤ)+ratio s d=(s:ℤ)^d := by exact_mod_cast ratio_sum hs d
  rw [hQ, Int.natCast_mul] at hl hh ⊢
  have hp' : (0:ℤ) < A := by omega
  have hd : (1:ℤ) ≤ (s:ℤ)^d := one_le_pow₀ (by omega)
  apply ends_scaled hd hp' (ratio_int hs d) h0 h1 ha ha' hn
  · linarith only [hl,congrArg (fun z : ℤ => z*u*A) he]
  · linarith only [hh,congrArg (fun z : ℤ => z*u*A) he,
      congrArg (fun z : ℤ => z*A) h₂]

/-- Propagation is stable for every signed input of size below A / s^d. -/
theorem propagate {x : Profile} (hs : 3 ≤ s) (hp : 0<A)
    (hQ : Q=ratio s d*A) (hx : x.represents A a)
    (ha : s^d*a.natAbs < A)
    (hr : ∀ i < d, ∃ m : ℕ, Q=s^i*m ∧ outsideAt x s m) :
    x.represents Q a := by
  have hq : 0<Q := hQ.symm ▸ Nat.mul_pos (ratio_pos ..) hp
  have hqi : (0:ℤ) < Q := by omega
  let b := x.value Q % (Q:ℤ)
  have hb : x.represents Q b := by
    unfold represents b
    rw [Int.emod_def]
    exact ⟨-(x.value Q / (Q:ℤ)),by ring⟩
  have hm := (hb.down hp hq (by rw [hQ];exact dvd_mul_left _ _)).diff hx
  have hh : ((s:ℤ)^d*a).natAbs < A := by simpa [Int.natAbs_mul,Int.natAbs_pow] using ha
  have hd := unique hs hp hQ (from_readings hq hb hr)
    (Int.emod_nonneg _ hqi.ne') (Int.emod_lt_of_pos _ hqi).le (by omega) (by omega) hm
  unfold represents
  simpa using dvd_sub hb hd

end LocalTransfer.Dyadic.Profile.Tree
