module
public import TwoPrimeWindows.PairedCarry

/-!
# The two-chain detector

The second word has to be the first multiplied by the shift. This
gives a constant-overhead detector on a grid whose order contains a
large power of the base. We keep an error of either sign.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Paired

open _root_.LocalTransfer.Dyadic.Profile.Tree

variable {s c d m V W u Q E : ℕ} {t a e z y : ℤ}

structure Observed (s c d V Q : ℕ) (t : ℤ) : Prop where
  powers : ∀ i < d, Strict s Q ((s:ℤ)^i*t)
  doubles : ∀ i ≤ c, Strict s Q ((2:ℤ)^i*t)
  guard : Strict s Q (V*t)

def Near (W Q : ℕ) (e : ℤ) :=
  -(Q:ℤ) < ((W:ℤ)+1)*e ∧ ((W:ℤ)+1)*e < Q

namespace Setup
variable (p : Setup s c d m V W u)
include p

/-- The first list alone propagates through the ratio W. -/
lemma supply_unique (hq : 0 < Q) (ht : 0 ≤ t) (hu : (s:ℤ)*t < Q)
    (obs : Observed s c d V Q t) (hd : (E:ℤ) ∣ t-a) (hQ : Q=W*E)
    (ha : (W+1)*a.natAbs < E) : t=a := by
  have hw := p.w_large
  have hs := p.base
  have he : (0:ℤ) < W := by omega
  have ht' : -(E:ℤ) < W*a ∧ (W:ℤ)*a < E := by
    have hh : (W:ℤ)*(a.natAbs:ℤ) < E := by
      exact_mod_cast (show W*a.natAbs < E by
        exact (Nat.mul_le_mul_right _ (Nat.le_succ W)).trans_lt ha)
    rcases le_or_gt 0 a with h|h
    · rw [show (a.natAbs:ℤ)=a by omega] at hh
      have := mul_nonneg he.le h
      omega
    · rw [show (a.natAbs:ℤ)= -a by omega,mul_neg] at hh
      have := mul_nonpos_of_nonneg_of_nonpos he.le h.le
      omega
  have he' : (Q:ℤ) = (W:ℤ)*E := by exact_mod_cast hQ
  have hsmall : -(Q:ℤ) < (W:ℤ)*(W*a) ∧ (W:ℤ)*(W*a) < Q := by
    rw [he',← mul_neg]
    exact ⟨mul_lt_mul_of_pos_left ht'.1 he,mul_lt_mul_of_pos_left ht'.2 he⟩
  obtain ⟨_,z,_,hz,_,_,hc,hu'⟩ := p.first_word hq ht hu obs.powers obs.doubles obs.guard
  have hq' : (Q:ℤ) ∣ (W:ℤ)*t-W*a := by
    rw [he',← mul_sub]
    exact mul_dvd_mul (dvd_refl _) hd
  have hh : (m:ℤ)*t+z=(W:ℤ)*a :=
    no_jump (by omega : (3:ℤ) ≤ s) (by omega) (by positivity) hu'
      (smaller_scale hsmall (by omega) (by omega)) (by simpa using dvd_sub hq' hc)
  have hx : 0 ≤ a := nonneg_of_mul_nonneg_right (by rw [← hh]; positivity) he
  have htm := le_mul_of_one_le_left ht (show (1:ℤ) ≤ m by have := p.shift; omega)
  have hwa := le_mul_of_one_le_left hx (show (1:ℤ) ≤ W by omega)
  by_contra hn
  have hbad := Int.natAbs_le_of_dvd_ne_zero hd (sub_ne_zero.mpr hn)
  omega

lemma ratio_lower : s ≤ u := by
  have hs := p.base
  apply Nat.le_of_mul_le_mul_left _ (show 0 < s-1 by omega)
  rw [← p.link]
  exact (Nat.mul_le_mul_right _ (show s-1 ≤ s by omega)).trans
    (p.square_le.trans (p.w_bounds.1.le.trans (Nat.le_succ _)))

lemma adjusted (hh : Near W Q e) :
    -(Q:ℤ) < (u:ℤ)*(((s:ℤ)-1)*e) ∧ (u:ℤ)*(((s:ℤ)-1)*e) < Q := by
  have he : (W:ℤ)+1 = ((s:ℤ)-1)*u := by
    rw [← Int.natCast_one,← Int.natCast_sub (show 1 ≤ s by have := p.base; omega)]
    exact_mod_cast p.link
  rw [← mul_assoc,mul_comm (u:ℤ),← he]
  exact hh

/-- A signed displacement at the base of the block determines the
only point that can survive the two chains. -/
theorem two_chains (hq : 0 < Q) (ht : 0 ≤ t) (hu : (s:ℤ)*t < Q)
    (obs : Observed s c d V Q t)
    (h₂ : ∀ i < d, Strict s Q ((s:ℤ)^i*(W*t)))
    (h₃ : Strict s Q (2*(W*t)))
    (hd : (Q:ℤ) ∣ (s:ℤ)^d*u*t-e) (he : Near W Q e) :
    (s:ℤ)^d*u*t=e := by
  obtain ⟨a,z,ha,hz,hz',h₁,hc,hmargin⟩ :=
    p.first_word hq ht hu obs.powers obs.doubles obs.guard
  let y := (m:ℤ)*t+z
  have hw : Strict s Q (W*t) := by simpa using h₂ 0 p.digits
  have hy' : 2*(s:ℤ)*y < Q := doubled p.base hq (hw.congr hc)
    (h₃.congr (by rw [← mul_sub]; exact dvd_mul_of_dvd_right hc _)) hmargin
  have hy : 0 ≤ y := by unfold y; positivity
  have htest (i : ℕ) (hi : i < d) : Strict s Q ((s:ℤ)^i*y) := by
    apply (h₂ i hi).congr
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right hc _
  have hle := le_mul_of_one_le_left hy (show (1:ℤ) ≤ 2*s by have := p.base; omega)
  obtain ⟨b,w,hb,hw₀,hw₁,h₄⟩ :=
    word_of_misses p.base hq (negative_tests htest) hy (hle.trans hy'.le)
  have hres : (Q:ℤ) ∣ (u:ℤ)*z-e := by
    obtain ⟨k,hk⟩ := hd
    refine ⟨k-u*((s:ℤ)-1)*a,?_⟩
    linarith only [hk,congrArg (fun v : ℤ => (u:ℤ)*v) h₁]
  obtain ⟨r,hr⟩ := hres
  have hr' : (u:ℤ)*z=r*Q+e := by linarith only [hr]
  have hw' : (W:ℤ)=(s:ℤ)^d+m := by exact_mod_cast p.second
  have hlink : (W:ℤ)+1=((s:ℤ)-1)*u := by
    rw [← Int.natCast_one,← Int.natCast_sub (show 1 ≤ s by have := p.base; omega)]
    exact_mod_cast p.link
  have eq : z+w=((s:ℤ)-1)*(m*a-b+r)*Q+((s:ℤ)-1)*e := by
    unfold y at h₄
    linarith only [h₄,congrArg (fun v : ℤ => (m:ℤ)*v) h₁,
      congrArg (fun v : ℤ => v*z) hw',congrArg (fun v : ℤ => v*z) hlink,
      congrArg (fun v : ℤ => ((s:ℤ)-1)*v) hr']
  obtain ⟨hm,hzero⟩ := coupling (by have := p.base; omega) (by omega)
    (by exact_mod_cast p.ratio_lower) hz hz' hw₀ hw₁ (p.adjusted he) hr' eq
  rw [← sub_eq_zero.mp hm] at hb
  have hz₀ := ha.rigid hb p.base p.last
  rw [hz₀,mul_zero,zero_mul,zero_add] at h₁
  rw [hzero,zero_mul,zero_add] at hr'
  linarith only [hr',congrArg (fun v : ℤ => (u:ℤ)*v) h₁]

end Setup

end LocalTransfer.Dyadic.Profile.Paired
