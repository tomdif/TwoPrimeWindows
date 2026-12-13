module
public import TwoPrimeWindows.SevenCover
import Mathlib.Tactic.NormNum

/-! # Exact infinite exceptions to the upper open third -/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile

variable {x : Profile} {a b : ℤ} {m n : ℕ}

lemma represents.shift (h : x.represents m a) (k : ℤ) : x.represents m (a-k*m) := by
  unfold represents at *
  rw [sub_right_comm]
  exact dvd_sub h (dvd_mul_left _ _)

lemma represents.nonnegative_equal
    (ha : x.represents m a) (hb : x.represents m b)
    (ha' : 0 ≤ a) (ha'' : a<m) (hb' : 0 ≤ b) (hb'' : b<m) : a=b := by
  by_contra h
  have := Int.natAbs_le_of_dvd_ne_zero (ha.diff hb) (sub_ne_zero.mpr h)
  rw [Int.natAbs_natCast] at this
  omega

lemma common.grid (h : x.common 6 a) (i j : ℕ) :
    x.represents (2^i*3^j) a := by
  apply (h (i+j)).down (by positivity) (by positivity)
  rw [pow_add]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd (by decide : 2 ∣ 6) _)
    (pow_dvd_pow_of_dvd (by decide : 3 ∣ 6) _)

theorem missesHigh.stable (h : x.missesHigh) :
    ∃ a : ℤ, x.common 6 a ∧ 0 ≤ a ∧ a < 12 := by
  obtain ⟨a,ha,h0,h1⟩ := h.small 0
  norm_num at ha h1
  have each (v : ℕ) : x.represents (72*6^v) a := by
    induction v with
    | zero => simpa using ha
    | succ v ih =>
      obtain ⟨b,hb,hb₀,hb₁⟩ := h.small (v+1)
      have hh := hb.down (m:=72*6^v) (by positivity) (by positivity)
        (mul_dvd_mul (dvd_refl _) (pow_dvd_pow _ (by omega)))
      have p : 0 < (6:ℤ)^v := by positivity
      rw [pow_succ] at hb₁
      have e := ih.nonnegative_equal hh h0 (by push_cast; omega)
        hb₀ (by push_cast; omega)
      exact e.symm ▸ hb
  exact ⟨a,fun j => (each j).down (by positivity) (by positivity)
    (dvd_mul_left _ _),h0,h1⟩

private lemma small_list (h : x.missesHigh) (ha : x.common 6 a) (h0 : 0 ≤ a) (h1 : a<12) :
    a=0 ∨ a=1 ∨ a=2 ∨ a=4 := by
  have t4 := (h 2 0).step (ha.grid 2 0)
  have t6 := (h 1 1).step (ha.grid 1 1)
  have t8 := (h 3 0).step (ha.grid 3 0)
  have t9 := (h 0 2).step (ha.grid 0 2)
  have t12 := (h 2 1).step (ha.grid 2 1)
  have d4 := t4 0
  have d4' := t4 1
  have d6 := t6 0
  have d8 := t8 0
  have d9 := t9 0
  have d12 := t12 0
  norm_num at d4 d4' d6 d8 d9 d12
  omega

private lemma low_of_four (h : x.represents n a) (hn : 0 < n) (hne : n ≠ 5)
    (ha : a=0 ∨ a=1 ∨ a=2 ∨ a=4) : x.low n := by
  by_cases hsmall : n ≤ 4
  · have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl <;>
      rcases ha with rfl | rfl | rfl | rfl <;>
      first | exact ⟨_, h, by decide, by decide⟩
            | exact ⟨_, h.shift 1, by decide, by decide⟩
            | exact ⟨_, h.shift 2, by decide, by decide⟩
            | exact ⟨_, h.shift 4, by decide, by decide⟩
  exact ⟨_,h,by omega,by omega⟩

theorem missesHigh_iff : x.missesHigh ↔
    ∃ a : ℤ, x.common 6 a ∧ (a=0 ∨ a=1 ∨ a=2 ∨ a=4) := by
  constructor
  · intro h
    obtain ⟨a,ha,h0,h1⟩ := h.stable
    exact ⟨a,ha,small_list h ha h0 h1⟩
  · rintro ⟨a,ha,hs⟩ i j
    apply low_of_four (ha.grid i j) (by positivity) _ hs
    cases i with
    | succ i => rw [pow_succ', mul_assoc]; omega
    | zero =>
      cases j with
      | zero => decide
      | succ j => rw [pow_zero,one_mul,pow_succ']; omega

#print axioms missesHigh_iff
end LocalTransfer.Dyadic.Profile
