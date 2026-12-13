module
public import TwoPrimeWindows.PairedCuts
public import TwoPrimeWindows.PairedStock
public import TwoPrimeWindows.PairedBudget

/-!
# A constant-cost doubling of the available radix length

The four lists have total length 4d plus a bounded number of tests.
Their end contains two full copies of the old power of the base.
Every cutoff incurs a bounded cost, even between the two chains.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Paired

open _root_.LocalTransfer.Dyadic.Profile.Tree Finset

variable {s c d m V W u F A P T : ℕ}

/-- A block from A to T increases the length from d to 2d. -/
structure Block (s c d F A T : ℕ) (R : Finset ℕ) : Prop
    extends Traced s F A T (2*c+9) (4*d+2) 4 R where
  near : NearCuts A T R
  next : stock s c (2*d) F ∣ T
  growth : s^d*A ≤ T
  carry : Carries s A T (s^d) R

namespace Setup
variable (p : Setup s c d m V W u)
include p

lemma opening (hp : 0 < A) (hf : stock s c d F ∣ A) :
    Traced s F A (V*A) 1 d 1 (readings (V*A) (chain s d)) ∧
    Carries s A (V*A) (s^d) (readings (V*A) (chain s d)) := by
  have h := p.first_list hp hf
  have hn := h.segment hp (dvd_mul_left _ _) (chain_one s p.digits)
  have hh := p.digits
  refine ⟨⟨⟨hn,(spaced_chain p.pos h).budget p.pos hn⟩,?_⟩,?_⟩
  · obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    have he := p.short_first hi
    rw [hi] at h ⊢
    exact h.route p.base (fun _ hl => chain_mem (Nat.lt_succ_of_le hl))
      (Nat.mul_le_mul_right _ he.2)
  · intro x a hx ha hb
    have hz : ((s:ℤ)^d*a).natAbs < A := by
      simpa [Int.natAbs_mul,Int.natAbs_pow] using hb
    refine Radix.propagate p.base hp p.first rfl ha (by omega) (by omega) ?_
    intro i hi
    obtain ⟨q,hq,he,_⟩ := h.realize (chain_mem hi)
    exact ⟨q,he,(hx q hq).outside⟩

lemma room_next {b : ℕ} (h : s^d*b < A) : (W+1)*b < V*A := by
  have h₁ := p.guard.trans p.available
  have h₂ := p.shift
  have h₃ := p.second
  calc
    _ ≤ 2*s^d*b := Nat.mul_le_mul_right _ (by omega)
    _ = 2*(s^d*b) := by rw [mul_assoc]
    _ < 2*A := Nat.mul_lt_mul_of_pos_left h (by decide)
    _ ≤ V*A := Nat.mul_le_mul_right _ p.first_bounds.1

/-- All four lists use actual divisors of the block end. -/
theorem block (hp : 0 < A) (hf : stock s c d F ∣ A) :
    ∃ R, Block s c d F A (W*(s^d*u*(V*A))) R := by
  let B := V*A
  let P := W*B
  let Y := s^d*u*B
  let T := W*Y
  have hs := p.pos
  have hu := hs.trans_le p.ratio_lower
  obtain ⟨h₁,carry₁⟩ := p.opening hp hf
  have hb : 0 < B := h₁.pos
  have hstock : V*stock s c d F ∣ B := mul_dvd_mul (dvd_refl _) hf
  have first := p.main_list hb hstock
  have h₂ := p.trace_main hb rfl first
  have hy : 0 < Y := by unfold Y; positivity
  have hear := p.early hb hstock
  have later := p.main_list hy (dvd_mul_of_dvd_right hstock (s^d*u))
  have he : T=s^d*u*P := by unfold T Y P; ring
  have h₃ := p.trace_pair h₂.pos (show P ∣ T by rw [he]; exact dvd_mul_left _ _)
    rfl rfl rfl hear later
  have all := (h₁.append h₂ hs).append h₃ hs
  refine ⟨_,⟨all.weaken hs (by omega) (by omega),?_,?_,?_,?_⟩⟩
  · have hd : s^d ≤ A := Nat.le_of_dvd hp
      (dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hf)
    have hv := p.first_bounds
    have hw := p.w_bounds
    have hwu : u ≤ s^d := by have := p.u_bounds; omega
    have h₄ : B ≤ A^2 := by
      rw [sq]
      exact Nat.mul_le_mul_right A (hv.2.trans hd)
    have h₅ : P ≤ B^2 := by
      rw [sq]
      exact Nat.mul_le_mul_right B (hw.2.trans (Nat.mul_le_mul hv.1 hd))
    have h₆ : T ≤ P^2 := by
      rw [he,sq]
      exact Nat.mul_le_mul_right P (Nat.mul_le_mul hw.1.le
        ((hwu.trans hd).trans h₁.lt.le))
    have h₇ := (near_of_end h₁.toSegment h₄).append (near_of_end h₂.toSegment h₅)
      h₁.toSegment h₂.toSegment
    exact h₇.append (near_of_end h₃.toSegment h₆) (h₁.toSegment.append h₂.toSegment)
      h₃.toSegment
  · change stock s c (2*d) F ∣ T
    rw [he]
    unfold stock
    rw [two_mul,pow_add]
    have hspan : stock s c d F ∣ P :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hf _) _
    rw [show s^d*s^d*2^c*F=s^d*stock s c d F by unfold stock; ring]
    exact mul_dvd_mul (dvd_mul_right _ _) hspan
  · change s^d*A ≤ T
    rw [he]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hu) (h₁.lt.trans h₂.lt).le
  · intro x a hx ha hsmall
    have hnext := p.room_next hsmall
    have hB := carry₁ x a hx.left.left ha hsmall
    have hP := p.supply_carry hb rfl first x a hx.left.right hB hnext
    exact p.extension_carry h₂.pos he rfl hear later x a hx.right hP (hnext.trans h₂.lt)

end Setup

end LocalTransfer.Dyadic.Profile.Paired
