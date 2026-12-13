module
public import TwoPrimeWindows.CostGains

/-!
# The inequality for partial recovery

The constant is uniform in the choice of intervals, lengths and
precision parameters. The product U/V records all the savings.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Cost

open Finset
open scoped Classical

variable {s X M Y W U V j e : ℕ} {Q : Set ℕ} {a : ℤ} {P : Finset ℕ}

theorem Retains.finish (h : Retains s Q a W Y X U V P)
    (hs : 2 ≤ s) (ha : Base s Q a W Y) (hx : 2*Y ≤ X)
    {B : Finset ℤ} (D : ℕ) (hb : B ⊆ shifts s W X)
    (he : (shifts s W X).card ≤ D*s^(late Q Y X \ P).card*B.card)
    (hbc : ∀ q ∈ late Q Y X \ P, Close s (s*a.natAbs) q B) :
    X*U ≤ 2*s*W*s^Y*D*V*s^count Q X := by
  let T := late Q Y X \ P
  let A := shifts s W X
  obtain ⟨C,hC,hc,hcc⟩ := h.2 X le_rfl B
    (fun x he => shifts_multiples _ (hb he)) hbc
  have hle : C.card ≤ 1 := ha.at_most_one hs hx (hC.trans hb) hcc
  have hbl : U*B.card ≤ s^Y*V*s^P.card := by
    simpa using hc.trans (Nat.mul_le_mul_left _ hle)
  have hcard : T.card + P.card ≤ count Q X := by
    unfold T count
    rw [card_sdiff_add_card_eq_card h.1]
    exact card_le_card sdiff_subset
  have hm := ha.pos
  have hs' : 0 < s := by omega
  have hX : X < 2*s*W*A.card := by
    unfold A
    rw [shifts_size hm,Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  calc
    _ ≤ (2*s*W*(D*s^T.card*B.card))*U :=
      Nat.mul_le_mul_right _ (hX.le.trans (Nat.mul_le_mul_left _ he))
    _ = (2*s*W*D*s^T.card)*(U*B.card) := by ring
    _ ≤ (2*s*W*D*s^T.card)*(s^Y*V*s^P.card) := Nat.mul_le_mul_left _ hbl
    _ = 2*s*W*s^Y*D*V*s^(T.card+P.card) := by rw [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs' hcard)

/-- For summable reciprocals the loss is bounded by one constant. -/
theorem Isolated.gains_summable (ha : Isolated s Q a M)
    (hs : 2 ≤ s) (pos : ∀ q ∈ Q, 0 < q) (ht : SummableTails Q) :
    ∃ C Z : ℕ, ∀ X ≥ Z, ∀ U V, Gains s Q a M X U V → X*U ≤ C*V*s^count Q X := by
  obtain ⟨Y,hy,hY⟩ := ht (s*a.natAbs)
  have hb := ha.base pos hy
  let W := M*Y.factorial
  refine ⟨2*s*W*s^Y*2,2*Y,fun X hx U V hr => ?_⟩
  obtain ⟨P,hP⟩ := hr.retains hs hb (dvd_mul_right ..)
  let T := late Q Y X \ P
  let A := shifts s W X
  have hT : T ⊆ late Q Y X := sdiff_subset
  have hq (q : ℕ) (hq : q ∈ T) : s*a.natAbs < q :=
    hy.trans_lt (mem_late.mp (hT hq)).2.1
  obtain ⟨B,hB,hb',hbc⟩ := ordinary_selection hs hq A
  have he := (loss_mono hT).trans (hY X)
  have h₁ : (A.card:ℚ)*(1/2) ≤ (A.card:ℚ)*(1-loss (s*a.natAbs) T) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h₂ : (A.card:ℚ) ≤ 2*(s:ℚ)^T.card * B.card := by linarith [h₁.trans hb']
  have hA : A.card ≤ 2*s^T.card * B.card := by exact_mod_cast h₂
  exact hP.finish hs hb hx 2 hB hA hbc

/-- For arbitrary schedules pay a subpower of the number of tests. -/
theorem Isolated.gains (ha : Isolated s Q a M) (hs : 2 ≤ s)
    (pos : ∀ q ∈ Q, 0 < q) (e : ℕ) :
    ∃ C Z : ℕ, ∀ X ≥ Z, ∀ U V, Gains s Q a M X U V →
      (X*U)^e ≤ C*(count Q X+1)*(V*s^count Q X)^e := by
  let c := s*a.natAbs
  let j := 8*e*c*c
  let Y := max (4*c) (2^j*c)
  let W := M*Y.factorial
  have hy : 4*c ≤ Y := le_max_left ..
  have ha' := ha.base pos (show c ≤ Y by omega)
  have hg : ContainsSmall W (2^j*c) := by
    intro i hi he
    exact dvd_mul_of_dvd_right (Nat.dvd_factorial hi (he.trans (le_max_right ..))) _
  let K := (2*s*W*s^Y)^e*2^(j+e+2)
  refine ⟨K,2*Y,fun X hx U V h => ?_⟩
  obtain ⟨P,hP⟩ := h.retains hs ha' (dvd_mul_right ..)
  let T := late Q Y X \ P
  let r := Nat.log 2 (count Q X+1)
  have hT : T ⊆ late Q Y X := sdiff_subset
  have hq (q : ℕ) (hq : q ∈ T) : 4*(s*a.natAbs) < q :=
    hy.trans_lt (mem_late.mp (hT hq)).2.1
  have hc : T.card ≤ count Q X := card_le_card (hT.trans sdiff_subset)
  have hn : T.card ≤ 2^(r+1) := hc.trans ((Nat.le_succ _).trans
    (Nat.lt_pow_succ_log_self (by decide) _).le)
  obtain ⟨k,hk,B,hB,hb,hbc⟩ := hg.selection (le_refl j) hs hq hn
    (show Multiples W (shifts s W X) from shifts_multiples)
  have hr : (2^k)^e ≤ 2^(j+e+2)*(count Q X+1) := by
    rw [← pow_mul]
    calc
      _ ≤ 2^(j+e+2+r) := Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_comm k]; omega)
      _ ≤ _ := by
        rw [pow_add]
        exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (Nat.succ_ne_zero _))
  unfold K
  calc
    _ ≤ (2*s*W*s^Y*2^k*V*s^count Q X)^e :=
      Nat.pow_le_pow_left (hP.finish hs ha' hx (2^k) hB hb hbc) _
    _ = ((2*s*W*s^Y)^e*(2^k)^e)*(V*s^count Q X)^e := by
      rw [← mul_pow,← mul_pow]; congr 1; ring
    _ ≤ _ := by
      rw [Nat.mul_assoc ((2*s*W*s^Y)^e) (2^(j+e+2))]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr)

end LocalTransfer.Dyadic.Profile.Cost
