module
public import TwoPrimeWindows.PairedWords
public import TwoPrimeWindows.PairedSetup

/-!
# Keeping the two phases on one side of zero

All distances are multiplied by the full modulus. Strict avoidance
under doubling gives a short representative. The V test prevents the
remaining digit fraction from approaching the upper endpoint.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Paired

open _root_.LocalTransfer.Dyadic.Profile.Tree

variable {s Q d c m V W u : ℕ} {t y z a : ℤ}

/-- Below the first possible wrap, a negative test gives the left arc. -/
lemma short_side (h : Strict s Q y) (hup : (s:ℤ)*y+Q < (s:ℤ)*Q) :
    (s:ℤ)*y < Q := by
  obtain ⟨r,⟨k,hk⟩,hl,hr⟩ := h
  rcases le_or_gt k 0 with h|h
  · have hm := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (Q:ℤ) by omega) h
    exact (mul_le_mul_of_nonneg_left (show y ≤ r by omega)
      (by omega : (0:ℤ) ≤ s)).trans_lt hr
  have hm := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ k by omega)
    (show 0 ≤ (Q:ℤ) by omega)
  have := mul_le_mul_of_nonneg_left (show r ≤ y-Q by linarith only [hk,hm])
    (show (0:ℤ) ≤ s by omega)
  linarith only [this,hl,hup]

lemma doubled (hs : 3 ≤ s) (hq : 0 < Q) (h : Strict s Q y)
    (hh : Strict s Q (2*y)) (hu : 2*(s:ℤ)*y+Q < 2*(s:ℤ)*Q) :
    2*(s:ℤ)*y < Q := by
  obtain ⟨r,⟨k,hk⟩,hl,hr⟩ := h
  have hs' : (3:ℤ) ≤ s := by omega
  have hq' : (0:ℤ) < Q := by omega
  have hp := mul_le_mul_of_nonneg_right hs' hq'.le
  have hpos : (0:ℤ) ≤ s := by omega
  rcases le_or_gt k 0 with h|h
  · have hm := mul_nonpos_of_nonneg_of_nonpos hq'.le h
    have he := (mul_le_mul_of_nonneg_left (show y ≤ r by omega) hpos).trans_lt hr
    have h' := short_side hh (by linarith only [hp,he])
    linarith only [h']
  have hm := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ k by omega) hq'.le
  have he := mul_le_mul_of_nonneg_left (show r ≤ y-Q by linarith only [hk,hm]) hpos
  have hneg := hh.neg.congr (a:=2*((Q:ℤ)-y)) (show (Q:ℤ) ∣ -(2*y)-2*((Q:ℤ)-y)
    from ⟨-2,by ring⟩)
  have h' := short_side hneg (by linarith only [he,hl,hp])
  linarith only [h',hu]

lemma successive_doubles (hs : 3 ≤ s) (hu : (s:ℤ)*t < Q)
    (h : ∀ i ≤ c, Strict s Q ((2:ℤ)^i*t)) :
    (s:ℤ)*(2:ℤ)^c*t < Q := by
  induction c with
  | zero => simpa using hu
  | succ i ih =>
    have he := ih (fun k hk => h k (by omega))
    have h₁ := h (i+1) le_rfl
    rw [pow_succ',mul_assoc] at h₁
    have hp := mul_le_mul_of_nonneg_right (show (3:ℤ) ≤ s by omega)
      (show (0:ℤ) ≤ Q by omega)
    have h₂ := short_side h₁ (by linarith only [hp,he])
    rw [pow_succ']
    linarith only [h₂]

lemma negative_tests (hh : ∀ i < d, Strict s Q ((s:ℤ)^i*t)) :
    Radix.test s Q d t := by
  intro i hi
  obtain ⟨r,⟨k,hk⟩,hl,hu⟩ := hh i hi
  exact ⟨k,by rw [show (s:ℤ)^i*t-k*Q=r by linarith only [hk]]; exact ⟨hl.le,hu.le⟩⟩

namespace Setup
variable (p : Setup s c d m V W u)
include p

lemma fraction (ht : 0 ≤ t) (hu : (s:ℤ)*t < Q) (hz' : z ≤ Q)
    (ha : (s:ℤ)^d*t=((s:ℤ)-1)*a*Q+z) (hv : Strict s Q (V*t)) :
    (s:ℤ)*z + Q < (s:ℤ)*Q := by
  let r := (V:ℤ)*t-a*Q
  have hs : (3:ℤ) ≤ s := by have := p.base; omega
  have hh : ((s:ℤ)-1)*r = ((s:ℤ)-2)*t + z := by
    unfold r
    linarith only [ha,congrArg (fun n : ℤ => n*t) p.v_identity]
  have hp : (0:ℤ) < (s:ℤ)-1 := by omega
  have hn := mul_nonneg (show 0 ≤ (s:ℤ)-2 by omega) ht
  have hq : 0 < (Q:ℤ) := (mul_nonneg (by omega : (0:ℤ) ≤ s) ht).trans_lt hu
  have h₁ := mul_lt_mul_of_pos_left hu (show 0 < (s:ℤ)-2 by omega)
  have h₂ := mul_le_mul_of_nonneg_left hz' (show 0 ≤ (s:ℤ) by omega)
  have h₃ := congrArg (fun n : ℤ => (s:ℤ)*n) hh
  have hsmall : (s:ℤ)*r < 2*Q := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [h₁,h₂,h₃]
  have he := hv.congr (a:=r) ⟨a,by unfold r; ring⟩
  have hx := short_side he (by linarith only [hsmall,mul_le_mul_of_nonneg_right hs hq.le])
  linarith only [mul_lt_mul_of_pos_left hx hp,h₃,
    mul_nonneg (show (0:ℤ) ≤ s by omega) hn]

/-- The second phase is literally m*t+z after removing an integer
multiple of Q. Its available margin is enough for one doubling. -/
lemma first_word (hq : 0 < Q) (ht : 0 ≤ t) (hu : (s:ℤ)*t < Q)
    (h : ∀ i < d, Strict s Q ((s:ℤ)^i*t))
    (hh : ∀ i ≤ c, Strict s Q ((2:ℤ)^i*t)) (hv : Strict s Q (V*t)) :
    ∃ a z : ℤ, Word s d a ∧ 0 ≤ z ∧ (s:ℤ)*z+Q < (s:ℤ)*Q ∧
      (s:ℤ)^d*t=((s:ℤ)-1)*a*Q+z ∧ (Q:ℤ) ∣ W*t-(m*t+z) ∧
      2*(s:ℤ)*(m*t+z)+Q < 2*(s:ℤ)*Q := by
  have hst := p.pos
  have ht' : t ≤ Q := (le_mul_of_one_le_left ht (by omega : (1:ℤ) ≤ s)).trans hu.le
  obtain ⟨a,z,ha,hz,hz',he⟩ := word_of_misses p.base hq (negative_tests h) ht ht'
  have hh' := p.fraction ht hu hz' he hv
  have he' : (W:ℤ) = (s:ℤ)^d+m := by exact_mod_cast p.second
  have hg : 2*(m:ℤ) ≤ (2:ℤ)^c := by exact_mod_cast p.guard
  refine ⟨a,z,ha,hz,hh',he,⟨((s:ℤ)-1)*a,?_⟩,?_⟩
  · rw [he']
    linarith only [he]
  · linarith only [successive_doubles p.base hu hh,hh',
      mul_le_mul_of_nonneg_right hg (mul_nonneg (show (0:ℤ) ≤ s by omega) ht)]

end Setup

end LocalTransfer.Dyadic.Profile.Paired
