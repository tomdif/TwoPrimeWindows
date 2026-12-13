module
public import TwoPrimeWindows.CostDivisors
public import TwoPrimeWindows.CostPackets

/-!
# A subpower loss for an arbitrary set of tests

Enlarge the fixed congruence once. At any scale the penalty beyond
s per ordinary test is bounded by a constant times the e-th root
of the count, for any prescribed positive integer e.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Cost

open Finset
open scoped Classical

variable {s e j c M n X Y L : ℕ} {A : Finset ℤ} {T P : Finset ℕ}
    {Q : Set ℕ} {a : ℤ}

theorem ContainsSmall.selection (h : ContainsSmall M (2^j*c)) (he : 8*e*c*c ≤ j)
    (hs : 2 ≤ s) (ht : ∀ q ∈ T, 4*c < q) (hn : T.card ≤ 2^n) (hm : Multiples M A) :
    ∃ k : ℕ, e*k ≤ j+n+1+e ∧
    ∃ B ⊆ A, A.card ≤ 2^k*s^T.card*B.card ∧ ∀ q ∈ T, Close s c q B := by
  let U := T.filter fun q => Nat.gcd q M < c
  have hU : U ⊆ T := filter_subset ..
  have hr (q : ℕ) (hq : q ∈ T \ U) : 0 < q ∧ c ≤ Nat.gcd q M := by
    obtain ⟨he,hh⟩ := mem_sdiff.mp hq
    exact ⟨lt_of_le_of_lt (Nat.zero_le _) (ht q he),
      le_of_not_gt (fun hg => hh (mem_filter.mpr ⟨he,hg⟩))⟩
  obtain ⟨B,hB,hb,hc⟩ := reserved_selection hs hm hr
  obtain ⟨k,hk,C,hC,he',hh⟩ := packet_selection hs (show ∀ q ∈ U, 4*c < q from
    fun q hq => ht _ (hU hq)) B
  refine ⟨k,?_,C,hC.trans hB,?_,?_⟩
  · have hu (q : ℕ) (hq : q ∈ U) : 0 < q ∧ Nat.gcd q M < c :=
      ⟨lt_of_le_of_lt (Nat.zero_le _) (ht q (hU hq)),(mem_filter.mp hq).2⟩
    have hl := h.log_loss he hu ((card_le_card hU).trans hn)
    have heq : (e:ℚ)*k ≤ (j:ℚ)+n+1+e := by
      linarith only [hl,mul_le_mul_of_nonneg_left hk (show (0:ℚ) ≤ e by positivity)]
    exact_mod_cast heq
  · calc
      _ ≤ s^(T \ U).card*(2^k*s^U.card*C.card) := hb.trans (Nat.mul_le_mul_left _ he')
      _ = 2^k*s^((T \ U).card+U.card)*C.card := by rw [pow_add]; ring
      _ = _ := by rw [card_sdiff_add_card_eq_card hU]
  · intro q hq
    by_cases e : q ∈ U
    · exact hh q e
    exact (hc q (mem_sdiff.mpr ⟨hq,e⟩)).subset hC

theorem Savings.estimate_any (h : Savings s Q a M Y L P)
    (hs : 2 ≤ s) (ha : Base s Q a M Y) (hl : L ≤ X) (hx : 2*Y ≤ X)
    (hy : 4*(s*a.natAbs) ≤ Y) (he : 8*e*(s*a.natAbs)*(s*a.natAbs) ≤ j)
    (hg : ContainsSmall M (2^j*(s*a.natAbs))) :
    (X*s^P.card)^e ≤ ((2*s*M)^e*2^(j+e+2))*(count Q X+1)*
      ((s-1)^P.card * s^count Q X)^e := by
  let T := late Q Y X \ P
  let r := Nat.log 2 (count Q X+1)
  have hT : T ⊆ late Q Y X := sdiff_subset
  have hq (q : ℕ) (hq : q ∈ T) : 4*(s*a.natAbs) < q :=
    hy.trans_lt (mem_late.mp (hT hq)).2.1
  have hc : T.card ≤ count Q X := card_le_card (hT.trans sdiff_subset)
  have hn : T.card ≤ 2^(r+1) := hc.trans ((Nat.le_succ _).trans
    (Nat.lt_pow_succ_log_self (by decide) _).le)
  obtain ⟨k,hk,B,hB,hb,hbc⟩ := hg.selection he hs hq hn
    (show Multiples M (shifts s M X) from shifts_multiples)
  have hr : (2^k)^e ≤ 2^(j+e+2)*(count Q X+1) := by
    rw [← pow_mul]
    calc
      _ ≤ 2^(j+e+2+r) := Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_comm k]; omega)
      _ ≤ _ := by
        rw [pow_add]
        exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (Nat.succ_ne_zero _))
  calc
    _ ≤ (2*s*M*2^k*(s-1)^P.card*s^count Q X)^e :=
      Nat.pow_le_pow_left (h.finish hs ha hl hx (2^k) hB hb hbc).le _
    _ = ((2*s*M)^e*(2^k)^e)*((s-1)^P.card*s^count Q X)^e := by
      rw [← mul_pow,← mul_pow]; congr 1; ring
    _ ≤ _ := by
      rw [Nat.mul_assoc ((2*s*M)^e) (2^(j+e+2))]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr)

end LocalTransfer.Dyadic.Profile.Cost
