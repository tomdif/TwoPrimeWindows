module
public import TwoPrimeWindows.MiddleStrip
public import Mathlib.Data.Nat.Find

/-! # From the minimal sufficient widths to a unique signed integer -/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile

variable {x : Profile} {m n : ℕ} {a b : ℤ}

lemma width_exists (p : ℕ) : ∃ L : ℕ, 2*p < 3*2^L := by
  have := p.lt_two_pow_self
  exact ⟨p,by omega⟩

def width (p : ℕ) := Nat.find (width_exists p)

theorem width_spec (p : ℕ) : 2*p < 3*2^width p :=
  Nat.find_spec (width_exists p)

lemma width_at_three : width 3 = 2 := by
  have h := width_spec 3
  have h' : width 3 ≤ 2 := Nat.find_min' (width_exists 3) (by decide)
  by_contra! ne
  have hk : 2^width 3 ≤ 2^(1:ℕ) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem three_readings :
    x.strip 6 2 ↔ ∃! a : ℤ, x.common 6 a :=
  strip_iff (by decide) (by decide) (by decide)

theorem all_strips :
    (∀ p : ℕ, Nat.Prime p → p ≠ 2 → x.strip (2*p) (width p)) ↔
      ∃! a : ℤ, x.ordinary a := by
  have hi (p : ℕ) (hp : Nat.Prime p) :
      x.strip (2*p) (width p) ↔ ∃! a : ℤ, x.common (2*p) a :=
    strip_iff (dvd_mul_right _ _) (mul_pos (by decide) hp.pos) (width_spec p)
  have down {p q : ℕ} (hq : 0<q) (hp : 0<p) (hd : q ∣ 2*p)
      {a} (ha : x.common (2*p) a) (i : ℕ) : x.represents (q^i) a :=
    (ha i).down (by positivity) (by positivity) (pow_dvd_pow_of_dvd hd _)
  constructor
  · intro h
    obtain ⟨a,ha,_⟩ := (hi _ Nat.prime_three).mp (h 3 Nat.prime_three (by decide))
    have ha₂ := down (by decide : 0<2) (by decide : 0<3) (by decide) ha
    refine ⟨a, from_prime_powers (x:=x) ?_, fun _ hb =>
      agree_dyadic (fun i => hb _ (by positivity)) ha₂⟩
    intro p k hp
    by_cases e : p=2
    · subst p
      exact ha₂ k
    obtain ⟨b,hb,_⟩ := (hi p hp).mp (h p hp e)
    have hb₂ := down (by decide : 0<2) hp.pos (dvd_mul_right _ _) hb
    rw [agree_dyadic ha₂ hb₂]
    exact down hp.pos hp.pos (dvd_mul_left _ _) hb k
  · rintro ⟨a,ha,_⟩ p hp _
    have hv : x.common (2*p) a := fun i => ha _ (pow_pos (mul_pos (by decide) hp.pos) i)
    exact (hi p hp).mpr ⟨a,hv,fun _ hb => agree_dyadic
      (down (by decide : 0<2) hp.pos (dvd_mul_right _ _) hb)
      (down (by decide : 0<2) hp.pos (dvd_mul_right _ _) hv)⟩

end LocalTransfer.Dyadic.Profile
