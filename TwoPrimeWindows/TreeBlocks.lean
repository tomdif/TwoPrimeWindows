module
public import TwoPrimeWindows.TreeSupply
public import TwoPrimeWindows.TreePerturbation

/-!
# From a list of multipliers to actual moduli

A block starts just above P and ends at T. The parameter F records
a common divisor that must be retained throughout the block.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Tree

open Finset

def chain (s d : ℕ) : Finset ℕ := (range d).image fun i : ℕ => s^i

def readings (T : ℕ) (U : Finset ℕ) : Finset ℕ := U.image fun u => T/u

def clear (x : Profile) (s : ℕ) (A : Finset ℕ) :=
  ∀ q ∈ A, Strict s q (x.value q)

def usable (F P T : ℕ) (U : Finset ℕ) :=
  ∀ u ∈ U, 0 < u ∧ u*F ∣ T ∧ u*P < T

structure Segment (F P T : ℕ) (A : Finset ℕ) : Prop where
  start : 0 < P
  span : P ∣ T
  last : T ∈ A
  holds : ∀ q ∈ A, P < q ∧ q ∣ T ∧ F ∣ q

variable {F P T u s d q D : ℕ} {A U V : Finset ℕ} {a y : ℤ} {x : Profile}

lemma Strict.outside (h : Strict s q (x.value q)) : Radix.outsideAt x s q := by
  obtain ⟨z,hz,hl,hu⟩ := h
  exact ⟨z,by unfold represents; simpa using dvd_neg.mpr hz,hl.le,hu.le⟩

lemma Strict.down (h : Strict s q (x.value q)) (ht : 0 < T) (hq : 0 < q)
    (hd : q ∣ T) : Strict s q (x.value T) := by
  apply h.congr
  simpa using dvd_neg.mpr (x.agree hq ht hd)

lemma Segment.lt (h : Segment F P T A) : P < T := (h.holds _ h.last).1
lemma Segment.pos (h : Segment F P T A) : 0 < T := h.start.trans h.lt

lemma chain_mem {i : ℕ} (hi : i < d) : s^i ∈ chain s d :=
  mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩

lemma chain_one (s : ℕ) (hd : 0 < d) : 1 ∈ chain s d := by
  simpa using chain_mem (s:=s) hd

lemma usable.realize (h : usable F P T U) (hu : u ∈ U) :
    ∃ q ∈ readings T U, T=u*q ∧ P < q ∧ F ∣ q := by
  obtain ⟨hp,⟨z,hz⟩,ht⟩ := h u hu
  rw [Nat.mul_assoc] at hz
  refine ⟨F*z,mem_image.mpr ⟨u,hu,?_⟩,hz,?_,dvd_mul_right _ _⟩
  · rw [hz,Nat.mul_div_cancel_left _ hp]
  · rw [hz] at ht
    exact Nat.lt_of_mul_lt_mul_left ht

lemma usable.segment (h : usable F P T U) (hp : 0 < P)
    (ht : P ∣ T) (h1 : 1 ∈ U) : Segment F P T (readings T U) := by
  refine ⟨hp,ht,mem_image.mpr ⟨1,h1,Nat.div_one _⟩,?_⟩
  intro q hq
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hq
  obtain ⟨r,_,he,hl,hf⟩ := h.realize hu
  have hd : T/u = r := by rw [he,Nat.mul_div_cancel_left _ (h u hu).1]
  rw [hd]
  exact ⟨hl,by rw [he]; exact dvd_mul_left _ _,hf⟩

lemma usable.checks (h : usable F P (s*D) U)
    (hp : 0 < P) (hu : u ∈ U)
    {r : ℕ} (ha : r*s*a.natAbs < P) (hh : clear x r (readings (s*D) U)) :
    Checks r s D a (x.value (s*D)) u := by
  obtain ⟨q,hq,he,hl,_⟩ := h.realize hu
  have ht := (h u hu).2.2
  exact ⟨q,hp.trans hl,he,ha.trans hl,
    (hh q hq).down (Nat.zero_lt_of_lt ht) (hp.trans hl)
      (by rw [he]; exact dvd_mul_left _ _)⟩

lemma valid_chain (hs : 3 ≤ s) (hp : 0 < P)
    (hf : s^d*F ∣ P) : usable F P (ratio s (d+1)*P) (chain s (d+1)) := by
  intro u hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  have hle := Nat.le_of_lt_succ (mem_range.mp hi)
  have hs' : 0 < s := by omega
  refine ⟨by positivity,dvd_mul_of_dvd_right
    (dvd_trans (mul_dvd_mul (pow_dvd_pow _ hle) (dvd_refl _)) hf) _,?_⟩
  exact Nat.mul_lt_mul_of_pos_right
    ((Nat.pow_le_pow_right hs' hle).trans_lt (ratio_lt_le hs d).1) hp

def ordinaryBlock (s d P : ℕ) :=
  readings (ratio s (d+1)*P) (chain s (d+1))

lemma ordinary_segment (hs : 3 ≤ s) (hp : 0 < P) (hf : s^d*F ∣ P) :
    Segment F P (ratio s (d+1)*P) (ordinaryBlock s d P) :=
  (valid_chain hs hp hf).segment hp (dvd_mul_left _ _) (chain_one _ (by omega))

lemma ordinary_carry (hs : 3 ≤ s) (hp : 0 < P) (hf : s^d*F ∣ P)
    (hx : x.represents P a) (ha : s^(d+1)*a.natAbs < P)
    (hh : clear x s (ordinaryBlock s d P)) : x.represents (ratio s (d+1)*P) a := by
  apply propagate hs hp rfl hx ha
  intro i hi
  obtain ⟨m,hm,he,_⟩ := (valid_chain hs hp hf).realize (chain_mem hi)
  exact ⟨m,he,(hh _ hm).outside⟩

end LocalTransfer.Dyadic.Profile.Tree
