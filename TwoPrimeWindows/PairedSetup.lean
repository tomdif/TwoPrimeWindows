module
public import TwoPrimeWindows.TreePath
public import Mathlib.Data.Nat.Log

/-!
# The two ratios and the shift

The short multiplier V measures the remaining fraction of the first
word. The second large multiplier W is congruent to minus one modulo
s minus one. The difference between W and the power of the base has
units digit two.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Paired

open _root_.LocalTransfer.Dyadic.Profile.Tree

structure Setup (s c d m V W u : ℕ) : Prop where
  base : 3 ≤ s
  length : 2 ≤ d
  available : 2^c ≤ s^d
  shift : 2 ≤ m
  last : (s:ℤ) ∣ (m:ℤ)-2
  guard : 2*m ≤ 2^c
  first : V = Radix.sum s d + 1
  second : W = s^d + m
  link : W+1 = (s-1)*u

variable {s c d m V W u : ℕ}

/-- A convenient shift for all integer bases. -/
def offset (s : ℕ) := 2 + s*(2*s-6)

/-- The required number of doublings depends logarithmically on the base. -/
def depth (s : ℕ) := Nat.clog 2 (2*offset s)

lemma depth_ge_two (s : ℕ) : 2 ≤ depth s := by
  have hp : 1 < Nat.clog 2 (2*offset s) := by
    rw [Nat.lt_clog_iff_pow_lt (by decide)]
    unfold offset
    rw [pow_one]
    omega
  exact hp

theorem choose_setup (hs : 3 ≤ s) (hd : depth s ≤ d) :
    ∃ V W u, Setup s (depth s) d (offset s) V W u := by
  have hm : 2 ≤ offset s := Nat.le_add_right _ _
  have ha : 2^(depth s) ≤ s^d :=
    (Nat.pow_le_pow_left (show 2 ≤ s by omega) _).trans
      (Nat.pow_le_pow_right (by omega) hd)
  refine ⟨_,_,Radix.sum s d + 2*(s-2),hs,(depth_ge_two s).trans hd,ha,hm,?_,
    Nat.le_pow_clog (by decide) _,rfl,rfl,?_⟩
  · unfold offset
    push_cast
    exact ⟨(↑(2*s-6 : ℕ) : ℤ),by ring⟩
  · apply Int.ofNat_inj.mp
    unfold offset
    simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_pow,
      Int.natCast_sub (show 6 ≤ 2*s by omega),Int.natCast_sub (show 2 ≤ s by omega),
      Int.natCast_sub (show 1 ≤ s by omega),Int.natCast_one,Nat.cast_ofNat]
    linarith only [Radix.identity s d]

namespace Setup
variable (p : Setup s c d m V W u)
include p

lemma pos : 0 < s := by have := p.base; omega
lemma digits : 0 < d := Nat.zero_lt_of_lt p.length
lemma square_le : s*s ≤ s^d := by simpa only [sq] using Nat.pow_le_pow_right p.pos p.length

lemma guard_pos : 1 ≤ c := by
  by_contra! hn
  have hh := p.guard
  rw [show c=0 by omega,pow_zero] at hh
  have := p.shift
  omega

lemma short_first {c' : ℕ} (h : d=c'+1) :
    s^c' < V ∧ V ≤ s^c'*(s-1) := by
  rw [p.first,h]
  refine ⟨by rw [Radix.sum]; omega,le_trans ?_ (ratio_short p.base c')⟩
  unfold ratio
  have hh := Nat.le_mul_of_pos_left (Radix.sum s (c'+1))
    (show 0 < s-2 by have := p.base; omega)
  omega

lemma first_bounds : 2 ≤ V ∧ V ≤ s^d := by
  have hd := p.digits
  have he := p.short_first (c':=d-1) (by omega)
  have hh : s^d = s^(d-1)*s := by rw [← pow_succ,Nat.sub_add_cancel hd]
  have hu := Nat.mul_le_mul_left (s^(d-1)) (show s-1 ≤ s by omega)
  have := Nat.pow_pos (n:=d-1) p.pos
  omega

lemma v_identity : ((s:ℤ)-1)*V = (s:ℤ)^d + (s-2:ℤ) := by
  rw [p.first,Int.natCast_add,Int.natCast_one]
  linarith only [Radix.identity s d]

lemma w_bounds : s^d < W ∧ W ≤ 2*s^d := by
  have := p.shift
  have := p.guard.trans p.available
  rw [p.second]
  omega

lemma w_large : 2*s ≤ W := by
  have := Nat.mul_le_mul_left s p.base
  have := p.square_le
  have := p.w_bounds
  omega

lemma u_bounds : 2*u ≤ W+1 ∧ 2 ≤ u ∧ u < W := by
  have hh := Nat.mul_le_mul_right u (show 2 ≤ s-1 by have := p.base; omega)
  have := p.w_large
  have := p.base
  have := p.link
  by_cases hu : u ≤ 1
  · have := Nat.mul_le_mul_left (s-1) hu
    omega
  omega

end Setup

end LocalTransfer.Dyadic.Profile.Paired
