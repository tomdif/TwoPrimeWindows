module
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push

/-!
# One fixed prime and sparse rows of a compatible system

A phase lies in the open middle two thirds about zero if it has a
representative of absolute value less than one third of the modulus.
-/
@[expose] public section
namespace LocalTransfer.Dyadic


structure Profile where
  value : ℕ → ℤ
  agree : ∀ {m n : ℕ}, 0 < m → 0 < n → m ∣ n →
      (m:ℤ) ∣ value n - value m

namespace Profile
variable {x : Profile} {m n : ℕ} {a b : ℤ}

def represents (x : Profile) (n : ℕ) (a : ℤ) := (n:ℤ) ∣ a - x.value n

def ordinary (x : Profile) (a : ℤ) := ∀ n, 0 < n → x.represents n a

def inArc (x : Profile) (n : ℕ) := ∃ a : ℤ, x.represents n a ∧ 3*a.natAbs < n

def row (x : Profile) (d : ℕ) := ∃ I : ℕ, ∀ i ≥ I, x.inArc (2^i*d)

theorem represents.down (h : x.represents n a) (hm : 0 < m) (hn : 0 < n) (e : m ∣ n) :
    x.represents m a := by
  have he := x.agree hm hn e
  have hd := dvd_trans (show (m:ℤ) ∣ (n:ℤ) by exact_mod_cast e) h
  unfold represents
  simpa using dvd_add hd he

lemma represents.diff (h : x.represents n a) (k : x.represents n b) :
    (n:ℤ) ∣ a-b := by
  unfold represents at h k
  simpa using dvd_sub h k

lemma double_equal (ha : x.represents n a) (hb : x.represents (2*n) b)
    (hs : 3*a.natAbs<n) (ht : 3*b.natAbs<2*n) : a=b := by
  have hd := ha.diff (hb.down (by omega) (by omega) (dvd_mul_left n 2))
  by_contra! hn
  have e := Int.natAbs_le_of_dvd_ne_zero hd (sub_ne_zero.mpr hn)
  rw [Int.natAbs_natCast] at e
  omega

theorem row.propagate {d : ℕ} (h : x.row d) :
    ∃ a : ℤ, ∀ i, x.represents (2^i*d) a := by
  obtain ⟨I,hI⟩ := h
  obtain ⟨a,ha,hs⟩ := hI I le_rfl
  have hd : 0 < d := Nat.pos_of_ne_zero (by intro hh; simp [hh] at hs)
  have hv (i : ℕ) (hi : I ≤ i) : x.represents (2^i*d) a ∧ 3*a.natAbs < 2^i*d := by
    induction i, hi using Nat.le_induction with
    | base => exact ⟨ha,hs⟩
    | succ i hi ih =>
      obtain ⟨b,hb,ht⟩ := hI (i+1) (by omega)
      have hc : 2^(i+1)*d = 2*(2^i*d) := by ring
      rw [hc] at hb ht ⊢
      have he := double_equal ih.1 hb ih.2 ht
      rw [he]
      exact ⟨hb,ht⟩
  refine ⟨a,fun i => ?_⟩
  rcases le_total I i with h|h
  · exact (hv i h).1
  · exact ha.down (by positivity) (by positivity)
      (mul_dvd_mul (pow_dvd_pow 2 h) (dvd_refl _))

theorem row.iff_lift {d : ℕ} (hd : 0 < d) :
    x.row d ↔ ∃ a : ℤ, ∀ i, x.represents (2^i*d) a := by
  refine ⟨row.propagate,?_⟩
  rintro ⟨a,h⟩
  refine ⟨3*a.natAbs,fun i hi => ⟨a,h i,?_⟩⟩
  exact hi.trans_lt (i.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_right _ hd))

lemma agree_dyadic (ha : ∀ i : ℕ, x.represents (2^i) a)
    (hb : ∀ i : ℕ, x.represents (2^i) b) : a=b := by
  by_contra hn
  let k := (a-b).natAbs
  have hd := (ha k).diff (hb k)
  have h := Int.natAbs_le_of_dvd_ne_zero hd (sub_ne_zero.mpr hn)
  rw [Int.natAbs_natCast] at h
  exact k.lt_two_pow_self.not_ge h

end Profile
end LocalTransfer.Dyadic
