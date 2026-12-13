module
public import TwoPrimeWindows.TreeBlocks

/-!
# Multiplying a word of zeros and ones

From a negative run of radix tests we extract the full word. A
multiplier congruent to two modulo the base cannot carry a nonzero
word back into the same alphabet.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Paired

open Radix

variable {s d Q : ℕ} {a b e u m : ℤ}

def Word (s : ℕ) : ℕ → ℤ → Prop
  | 0, x => x = 0
  | d+1, x => ∃ y r : ℤ, Word s d y ∧ (r = 0 ∨ r = 1) ∧ x = s*y+r

lemma Word.prepend (h : Word s d u) (he : e = 0 ∨ e = 1) :
    Word s (d+1) ((s:ℤ)^d*e+u) := by
  induction d generalizing u with
  | zero =>
    rw [Word] at h
    exact ⟨0,e,rfl,he,by simp [h]⟩
  | succ d ih =>
    obtain ⟨y,r,hy,hr,rfl⟩ := h
    exact ⟨_,r,ih hy,hr,by ring⟩

private lemma unit_digit (hs : 3 ≤ s) (he : e=0 ∨ e=1) (hu : u=0 ∨ u=1)
    (hd : (s:ℤ) ∣ 2*e-u) : e=0 ∧ u=0 := by
  by_contra hn
  have h := Int.natAbs_le_of_dvd_ne_zero hd (by omega)
  omega

/-- The obstruction occurs at the lowest nonzero digit. -/
theorem Word.rigid (ha : Word s d a) (hb : Word s d (m*a))
    (hs : 3 ≤ s) (hm : (s:ℤ) ∣ m-2) : a=0 := by
  induction d generalizing a with
  | zero => exact ha
  | succ d ih =>
    obtain ⟨x,e,hx,he,rfl⟩ := ha
    obtain ⟨y,u,hy,hu,h⟩ := hb
    have hd : (s:ℤ) ∣ 2*e-u := by
      obtain ⟨k,hk⟩ := hm
      refine ⟨y-m*x-k*e,?_⟩
      linarith only [h,congrArg (fun z => z*e) hk]
    obtain ⟨rfl,rfl⟩ := unit_digit hs he hu hd
    have hxy : y=m*x := by
      apply mul_left_cancel₀ (show (s:ℤ) ≠ 0 by omega)
      linarith only [h]
    rw [hxy] at hy
    simp [ih hx hy]

lemma word_of_misses (hs : 3 ≤ s) (hq : 0 < Q) (ht : test s Q d b)
    (hb : 0 ≤ b) (hu : b ≤ Q) :
    ∃ a z : ℤ, Word s d a ∧ 0 ≤ z ∧ z ≤ Q ∧
      (s:ℤ)^d*b=((s:ℤ)-1)*a*Q+z := by
  induction d generalizing b with
  | zero => exact ⟨0,b,rfl,hb,hu,by simp⟩
  | succ d ih =>
    obtain ⟨e,he,hv,hw⟩ := split_digit hs hq hb hu ht
    have tt : test s Q d (s*b-((s:ℤ)-1)*e*Q) := by
      intro i hi
      obtain ⟨k,hk⟩ := ht (i+1) (by omega)
      refine ⟨k-(s:ℤ)^i*((s:ℤ)-1)*e,?_⟩
      rw [show (s:ℤ)^i*(s*b-((s:ℤ)-1)*e*Q) -
        (k-(s:ℤ)^i*((s:ℤ)-1)*e)*Q = (s:ℤ)^(i+1)*b-k*Q by ring]
      exact hk
    obtain ⟨a,z,ha,hz,hu',h⟩ := ih tt hv hw
    exact ⟨_,_,ha.prepend he,hz,hu',by rw [pow_succ]; linarith only [h]⟩

end LocalTransfer.Dyadic.Profile.Paired
