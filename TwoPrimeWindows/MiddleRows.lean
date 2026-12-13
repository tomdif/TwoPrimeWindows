module
public import TwoPrimeWindows.DyadicProfile

/-!
# Finite rows and the endpoints of the open middle third
The modulus at the end of one row need only divide the last modulus of the
next row. The sequence of individual probes need not be a divisibility chain.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile

variable {x : Profile} {m n : ℕ} {a b : ℤ}

def outside (x : Profile) (n : ℕ) : Prop :=
  ∃ a : ℤ, x.represents n a ∧ 3*a.natAbs ≤ n

def edge (x : Profile) (n : ℕ) : Prop :=
  ∃ a : ℤ, x.represents n a ∧ 3*a.natAbs = n

lemma edge.div (h : x.edge n) : 3 ∣ n := by
  obtain ⟨a,_,ha⟩ := h
  exact ⟨a.natAbs, ha.symm⟩

lemma edge.incompatible (h : x.edge m) (hm : 0 < m) (hp : 0 < n) (hd : 3*m ∣ n) : ¬x.edge n := by
  rintro ⟨b,hb,ek⟩
  obtain ⟨a,ha,em⟩ := h
  have kn : m ∣ b.natAbs := by
    rw [← ek] at hd
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) hd
  have d := ha.diff (hb.down hm hp (dvd_trans (dvd_mul_left _ 3) hd))
  have hkb : (m:ℤ) ∣ b := Int.natAbs_dvd_natAbs.mp (by simpa using kn)
  have dm : (m:ℤ) ∣ a := by simpa using dvd_add d hkb
  have le := Int.natAbs_le_of_dvd_ne_zero dm (by omega)
  rw [Int.natAbs_natCast] at le
  omega

lemma short_equal (ha : x.represents m a) (hb : x.represents n b)
    (hm : 0 < m) (hn : 0 < n) (hd : m ∣ n) (hs : a.natAbs+b.natAbs < m) : a=b := by
  have dt := ha.diff (hb.down hm hn hd)
  by_contra h
  have e := Int.natAbs_le_of_dvd_ne_zero dt (sub_ne_zero.mpr h)
  rw [Int.natAbs_natCast] at e
  omega

/-- Read at most L+1 consecutive doubles, starting at n. -/
theorem row_end {L : ℕ}
    (h : ∀ i ≤ L, x.inArc (2^i*n)) :
    ∃ a : ℤ, x.represents (2^L*n) a ∧ 3*a.natAbs < n := by
  induction L with
  | zero => simpa [inArc] using h 0 le_rfl
  | succ L ih =>
    obtain ⟨a,ha,hs⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨b,hb,ht⟩ := h (L+1) le_rfl
    have he : 2^(L+1)*n = 2*(2^L*n) := by ring
    rw [he] at hb ht ⊢
    have hn' : n ≤ 2^L*n := Nat.le_mul_of_pos_left n (by positivity)
    have hv := double_equal ha hb (hs.trans_le hn') ht
    exact ⟨b,hb,hv ▸ hs⟩

def avoids (x : Profile) (N L : ℕ → ℕ) : Prop :=
  ∃ J, ∀ j ≥ J, ∀ h ≤ L j, x.outside (2^h * N j)

def clears (N L : ℕ → ℕ) : Prop :=
  ∀ j, ∀ h ≤ L j, 3 ∣ 2^h*N j →
    ∃ J, ∀ k ≥ J, 3*(2^h*N j) ∣ N k

variable {N L : ℕ → ℕ}

lemma avoids.strict (hv : x.avoids N L) (hp : ∀ j, 0 < N j) (he : clears N L) :
    ∃ J, ∀ j ≥ J, ∀ h ≤ L j, x.inArc (2^h*N j) := by
  obtain ⟨J,hJ⟩ := hv
  suffices hh : ∃ K, ∀ k ≥ K, ∀ r ≤ L k, ¬x.edge (2^r*N k) by
    obtain ⟨K,hK⟩ := hh
    refine ⟨max J K, fun j hj h hi => ?_⟩
    obtain ⟨a,ha,hs⟩ := hJ j (by omega) h hi
    exact ⟨a,ha,hs.lt_of_ne (fun e => hK j (by omega) h hi ⟨a,ha,e⟩)⟩
  by_cases h : ∃ j, ∃ r ≤ L j, x.edge (2^r*N j)
  · obtain ⟨j,r,hr,hh⟩ := h
    obtain ⟨K,hK⟩ := he j r hr hh.div
    exact ⟨K, fun k hk s _ => hh.incompatible
      (mul_pos (by positivity) (hp j)) (mul_pos (by positivity) (hp k))
      (dvd_trans (hK k hk) (dvd_mul_left _ _))⟩
  · exact ⟨0,fun j _ i hi hv => h ⟨j,i,hi,hv⟩⟩

end LocalTransfer.Dyadic.Profile
