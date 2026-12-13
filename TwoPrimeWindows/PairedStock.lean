module
public import TwoPrimeWindows.PairedLift

/-!
# Divisors for the two-chain construction

The ordinary list supplies V. The next list supplies W. Both can
then be used again on the same extension, whose first chain starts
at an auxiliary end.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Paired

open _root_.LocalTransfer.Dyadic.Profile.Tree Finset

variable {s c d m V W u F A B P Y : ℕ}

def stock (s c d F : ℕ) := s^d*2^c*F

namespace Setup
variable (p : Setup s c d m V W u)
include p

lemma first_list (hp : 0 < A) (hf : stock s c d F ∣ A) :
    usable F A (V*A) (chain s d) := by
  have hs := p.pos
  have hd : s^d*F ∣ A := dvd_trans
    (mul_dvd_mul (dvd_mul_right _ _) (dvd_refl _)) hf
  intro v hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  have hl := mem_range.mp hi
  exact ⟨by positivity,
    dvd_mul_of_dvd_right (dvd_trans (mul_dvd_mul (pow_dvd_pow _ hl.le) (dvd_refl _)) hd) _,
    Nat.mul_lt_mul_of_pos_right ((Nat.pow_le_pow_right hs
      (show i ≤ d-1 by omega)).trans_lt (p.short_first (c':=d-1) (by omega)).1) hp⟩

lemma main_list (hp : 0 < B) (hf : V*stock s c d F ∣ B) :
    usable F B (W*B) (mainList s c d V) := by
  have hs := p.pos
  have hV := p.first_bounds
  have hW := p.w_bounds
  have hd := dvd_trans (dvd_mul_left _ _) hf
  intro v hv
  have hsmall : 0 < v ∧ v ≤ s^d ∧ v*F ∣ B := by
    rcases mem_union.mp hv with hx|hx
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      have hl := Nat.le_of_lt_succ (mem_range.mp hi)
      exact ⟨by positivity,Nat.pow_le_pow_right hs hl,dvd_trans
        (mul_dvd_mul (dvd_mul_of_dvd_left (pow_dvd_pow _ hl) _) (dvd_refl _)) hd⟩
    rcases mem_union.mp hx with hy|hy
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      have hl := Nat.le_of_lt_succ (mem_range.mp hi)
      exact ⟨by positivity,(Nat.pow_le_pow_right (by decide) hl).trans p.available,
        dvd_trans (mul_dvd_mul (dvd_mul_of_dvd_right (pow_dvd_pow _ hl) _) (dvd_refl _)) hd⟩
    rw [mem_singleton.mp hy]
    exact ⟨by omega,hV.2,dvd_trans (mul_dvd_mul (dvd_refl _) (dvd_mul_left _ _)) hf⟩
  exact ⟨hsmall.1,dvd_mul_of_dvd_right hsmall.2.2 _,
    Nat.mul_lt_mul_of_pos_right (hsmall.2.1.trans_lt hW.1) hp⟩

lemma early (hp : 0 < B) (hf : V*stock s c d F ∣ B) :
    usable F (W*B) (s^d*u*B) (front s d) := by
  have hs := p.pos
  have hd := p.length
  have hb := p.base
  have hguard := p.guard_pos
  have hu := p.link
  have hf₁ : stock s c d F ∣ B := dvd_trans (dvd_mul_left _ _) hf
  have hW : W < s*u := by
    have := Nat.mul_le_mul_right u (show s-1 ≤ s by omega)
    omega
  intro v hv
  have hsmall : 0 < v ∧ v ≤ s^(d-1) ∧ v*F ∣ B := by
    rcases mem_union.mp hv with hx|hx
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      have hl := mem_range.mp hi
      exact ⟨by positivity,Nat.pow_le_pow_right hs (by omega),dvd_trans
        (mul_dvd_mul (dvd_mul_of_dvd_left (pow_dvd_pow _ hl.le) _) (dvd_refl _)) hf₁⟩
    rw [mem_singleton.mp hx]
    have ha : s ≤ s^(d-1) := by
      simpa using Nat.pow_le_pow_right hs (show 1 ≤ d-1 by omega)
    have hh : 2 ∣ 2^c := dvd_pow_self 2 (by omega)
    exact ⟨by decide,by omega,
      dvd_trans (mul_dvd_mul (dvd_mul_of_dvd_right hh _) (dvd_refl _)) hf₁⟩
  refine ⟨hsmall.1,dvd_mul_of_dvd_right hsmall.2.2 _,?_⟩
  rw [← mul_assoc]
  apply Nat.mul_lt_mul_of_pos_right _ hp
  calc
    _ ≤ s^(d-1)*W := Nat.mul_le_mul_right _ hsmall.2.1
    _ < s^(d-1)*(s*u) := Nat.mul_lt_mul_of_pos_left hW (Nat.pow_pos hs)
    _ = _ := by rw [← mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]

end Setup

end LocalTransfer.Dyadic.Profile.Paired
