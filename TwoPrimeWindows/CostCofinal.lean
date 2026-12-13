module
public import TwoPrimeWindows.CostGainBound
public import TwoPrimeWindows.TreeSchedule
public import TwoPrimeWindows.CostRecovery

/-!
# Uniform constants on divisible tails

If every late test has a sufficiently large common divisor with a
fixed modulus, every ordinary selection keeps at least 1/s. No
summability condition is needed, even for the divergence theorem.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Cost

open Finset
open scoped Classical

variable {Q : Set ℕ} {s M W Y X U V K : ℕ} {a : ℤ}

/-- Only the common divisors with W are needed. -/
lemma Base.gains (h : Base s Q a W Y) (hs : 2 ≤ s) (hd : M ∣ W)
    (hg : ∀ q ∈ Q, Y < q → s*a.natAbs ≤ Nat.gcd q W)
    (hx : 2*Y ≤ X) (hr : Gains s Q a M X U V) :
    X*U ≤ 2*s*W*s^Y*V*s^count Q X := by
  obtain ⟨P,hP⟩ := hr.retains hs h hd
  let T := late Q Y X \ P
  have ht (q : ℕ) (hq : q ∈ T) : 0 < q ∧ s*a.natAbs ≤ Nat.gcd q W := by
    obtain ⟨he,hl,_⟩ := mem_late.mp (mem_sdiff.mp hq).1
    exact ⟨h.positive q he,hg q he hl⟩
  obtain ⟨B,hB,hb,hbc⟩ := reserved_selection hs
    (show Multiples W (shifts s W X) from shifts_multiples) ht
  simpa only [mul_one] using hP.finish hs h hx 1 hB (by simpa using hb) hbc

/-- Exact finite form at zero, even if the reciprocal series diverges. -/
theorem Isolated.zero_gains (ha : Isolated s Q 0 M) (hs : 2 ≤ s)
    (pos : ∀ q ∈ Q, 0 < q) (hr : Gains s Q 0 M X U V) :
    X*U ≤ 2*s*M*V*s^count Q X := by
  have hb : Base s Q 0 M 0 :=
    ⟨ha,pos,fun q hq h => ((pos q hq).not_ge h).elim,by simp⟩
  simpa using hb.gains hs (dvd_refl _) (by simp) (by simp) hr

theorem Isolated.cofinal_gains (ha : Isolated s Q a M) (hs : 2 ≤ s)
    (pos : ∀ q ∈ Q, 0 < q) (ht : Tree.Cofinal Q) :
    ∃ C Z : ℕ, ∀ X ≥ Z, ∀ U V, Gains s Q a M X U V → X*U ≤ C*V*s^count Q X := by
  let c := s*a.natAbs
  obtain ⟨L,hL⟩ := ht (c+1) (Nat.succ_pos _)
  let Y := max L (c+1)
  have hc : c+1 ≤ Y := le_max_right ..
  have hb := ha.base pos (show c ≤ Y by omega)
  let W := M*Y.factorial
  have hw : c+1 ∣ W := dvd_mul_of_dvd_right (Nat.dvd_factorial (Nat.succ_pos _) hc) _
  have hg (q : ℕ) (hq : q ∈ Q) (hl : Y < q) : c ≤ Nat.gcd q W := by
    have hq' := pos q hq
    exact (Nat.le_succ _).trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left W hq')
      (Nat.dvd_gcd (hL q hq ((le_max_left ..).trans hl.le)) hw))
  exact ⟨2*s*W*s^Y,2*Y,fun _ hx _ _ hr => hb.gains hs (dvd_mul_right ..) hg hx hr⟩

lemma Isolated.exact_gains (ha : Isolated s Q a M) (hs : 2 ≤ s)
    (pos : ∀ q ∈ Q, 0 < q) (hr : Rigid s Q) (k : ℕ) :
    ∃ X : ℕ, Gains s Q a M X (s^k) ((s-1)^k) := by
  induction k with
  | zero => exact ⟨0,by simp only [pow_zero]; exact .start _⟩
  | succ k ih =>
    obtain ⟨X,hX⟩ := ih
    obtain ⟨p,hp,hh⟩ := ha.unbounded pos (max X (Arc.denom s 1*(s*a.natAbs)))
    obtain ⟨hx,hc⟩ := max_lt_iff.mp hh
    obtain ⟨L,hL⟩ := ha.finite pos hr (pos p hp)
    have hrec : Recovers s Q a M p (max p L) :=
      Recovers.mono hL (dvd_refl _) (le_max_right ..)
    have hn := (hrec.narrow hs (pos p hp) (by decide : 0 < 1)).capture hs hc.le
    refine ⟨max p L,?_⟩
    simpa only [mul_one,pow_succ] using hX.step hp hx (le_max_left ..) (by decide : 0 < 1) hn

lemma Isolated.divergence (ha : Isolated s Q a M) (hs : 2 ≤ s)
    (pos : ∀ q ∈ Q, 0 < q) (hr : Rigid s Q)
    (hh : ∃ C Z : ℕ, ∀ X ≥ Z, ∀ U V, Gains s Q a M X U V → X*U ≤ C*V*s^count Q X)
    (K : ℕ) : ∃ L, ∀ X ≥ L, K*X < s^count Q X := by
  obtain ⟨C,Z,hC⟩ := hh
  let k := (s-1)*(C*(K+1))
  obtain ⟨L,hL⟩ := ha.exact_gains hs pos hr k
  have hh : 0 < s-1 := by omega
  have hg : C*(K+1)*(s-1)^k ≤ s^k := by
    apply Nat.le_of_mul_le_mul_left _ hh
    rw [← Nat.mul_assoc]
    exact pow_gain hs k
  refine ⟨max Z L,fun X hx => ?_⟩
  obtain ⟨hz,hl⟩ := max_le_iff.mp hx
  rcases eq_zero_or_pos X with rfl|hX
  · rw [mul_zero]; exact Nat.pow_pos (by omega)
  by_cases hc : C=0
  · have := hC X hz _ _ (hL.extend hl)
    rw [hc,zero_mul,zero_mul] at this
    exact ((Nat.mul_pos hX (Nat.pow_pos (show 0 < s by omega))).not_ge this).elim
  have he := hC X hz _ _ (hL.extend hl)
  apply Nat.lt_of_mul_lt_mul_left (a:=C*(s-1)^k)
  calc
    _ < C*(s-1)^k*((K+1)*X) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hX)
        (Nat.mul_pos (Nat.pos_of_ne_zero hc) (Nat.pow_pos hh))
    _ = X*(C*(K+1)*(s-1)^k) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ hg).trans he

/-- Cofinal divisibility is enough for divergence, even if arbitrarily
large finite blocks have very large reciprocal sums. -/
theorem cofinal_divergence (hs : 3 ≤ s) (pos : ∀ q ∈ Q, 0 < q)
    (hr : Rigid s Q) (ht : Tree.Cofinal Q) (K : ℕ) :
    ∃ L, ∀ X ≥ L, K*X < s^count Q X := by
  obtain ⟨a,M,ha⟩ := isolation pos hr
  have hs' : 2 ≤ s := by omega
  exact ha.divergence hs' pos hr (ha.cofinal_gains hs' pos ht) K

theorem zero_divergence (ha : Isolated s Q 0 M) (hs : 3 ≤ s) (pos : ∀ q ∈ Q, 0 < q)
    (hr : Rigid s Q) (K : ℕ) : ∃ L, ∀ X ≥ L, K*X < s^count Q X := by
  have hs' : 2 ≤ s := by omega
  exact ha.divergence hs' pos hr ⟨2*s*M,0,fun _ _ _ _ => ha.zero_gains hs' pos⟩ K

end LocalTransfer.Dyadic.Profile.Cost
