module
public import TwoPrimeWindows.CostPowerGap

/-!
# Grouping arc selections with a controlled cost

Each coordinate costs a factor s, with no further loss if its common
divisor is large. A group with total loss at most 1/2 costs one extra
factor two. There are at most 1 + 4 times the loss such groups.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Cost

open Finset
open scoped Classical

variable {T : Finset ℕ} {s M q c : ℕ} {A : Finset ℤ}

lemma Small.reserve_of_dvd {z : ℤ} (h : Small s 1 q z)
    (hz : (M:ℤ) ∣ z) (hc : c ≤ Nat.gcd q M) : Small s c q z := by
  obtain ⟨u,hu,hb⟩ := h
  let d := Nat.gcd q M
  have hd : (d:ℤ) ∣ u := by
    have hq : (d:ℤ) ∣ q := by exact_mod_cast Nat.gcd_dvd_left q M
    have hM : (d:ℤ) ∣ M := by exact_mod_cast Nat.gcd_dvd_right q M
    simpa using dvd_add (dvd_trans hq hu) (dvd_trans hM hz)
  have he : d ∣ u.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
  have ht : d ∣ q-s*u.natAbs := Nat.dvd_sub (Nat.gcd_dvd_left ..)
    (dvd_mul_of_dvd_right he _)
  have hh := hc.trans (Nat.le_of_dvd (by omega) ht)
  exact ⟨u,hu,by omega⟩

lemma reserved_selection (hs : 2 ≤ s) (hm : Multiples M A)
    (ht : ∀ q ∈ T, 0 < q ∧ c ≤ Nat.gcd q M) :
    ∃ B ⊆ A, A.card ≤ s^T.card*B.card ∧ ∀ q ∈ T, Close s c q B := by
  induction T using Finset.induction_on with
  | empty => exact ⟨A,Subset.rfl,by simp,by simp⟩
  | @insert q T hn ih =>
    obtain ⟨hp,hg⟩ := ht q (mem_insert_self ..)
    obtain ⟨B,hB,hb,hc⟩ := ih (fun r hr => ht r (mem_insert_of_mem hr))
    obtain ⟨C,hC,he,hh⟩ := arc_packing hs hp (show 1 ≤ q from hp) B
    have hk : B.card ≤ s*C.card := by
      rw [Nat.sub_add_cancel hp,Nat.mul_right_comm s] at he
      exact Nat.le_of_mul_le_mul_right he hp
    refine ⟨C,hC.trans hB,?_,?_⟩
    · rw [card_insert_of_notMem hn,pow_succ,Nat.mul_assoc]
      exact hb.trans (Nat.mul_le_mul_left _ hk)
    · intro r hr
      rcases mem_insert.mp hr with rfl|e
      · exact fun x hx y hy => (hh x hx y hy).reserve_of_dvd
          (dvd_sub (hm x (hB (hC hx))) (hm y (hB (hC hy)))) hg
      exact (hc r e).subset hC

private lemma half_selection (hs : 2 ≤ s)
    (ht : ∀ q ∈ T, 4*c < q) (hl : loss c T ≤ 1/2) (A : Finset ℤ) :
    ∃ B ⊆ A, A.card ≤ 2*s^T.card*B.card ∧ ∀ q ∈ T, Close s c q B := by
  obtain ⟨B,hB,hb,hc⟩ := ordinary_selection hs
    (show ∀ q ∈ T, c < q from fun q hq => by have := ht q hq; omega) A
  refine ⟨B,hB,?_,hc⟩
  have he : (A.card:ℚ) ≤ 2*s^T.card*(B.card:ℚ) := by
    have := mul_le_mul_of_nonneg_left hl (show 0 ≤ (A.card:ℚ) by positivity)
    linarith
  exact_mod_cast he

private lemma packet (ht : ∀ q ∈ T, 4*c < q) (hl : 1/2 < loss c T) :
    ∃ U ⊆ T, 1/4 < loss c U ∧ loss c U ≤ 1/2 := by
  induction T using Finset.induction_on with
  | empty => norm_num [loss] at hl
  | @insert q T hn ih =>
    rcases lt_or_ge (1/2) (loss c T) with hh|hh
    · obtain ⟨U,hU,h⟩ := ih (fun r hr => ht r (mem_insert_of_mem hr)) hh
      exact ⟨U,hU.trans (subset_insert ..),h⟩
    have hq := ht q (mem_insert_self ..)
    have he : 4*(c:ℚ) < q := by exact_mod_cast hq
    have hp : (0:ℚ) < q := by linarith
    have hw : (c:ℚ)/q ≤ 1/4 := (div_le_iff₀ hp).mpr (by linarith)
    rw [show loss c (insert q T) = (c:ℚ)/q+loss c T from sum_insert hn] at hl
    exact ⟨T,subset_insert ..,by linarith,hh⟩

theorem packet_selection (hs : 2 ≤ s) (ht : ∀ q ∈ T, 4*c < q)
    (A : Finset ℤ) :
    ∃ k : ℕ, (k:ℚ) ≤ 4*loss c T + 1 ∧
    ∃ B ⊆ A, A.card ≤ 2^k*s^T.card*B.card ∧ ∀ q ∈ T, Close s c q B := by
  induction T using Finset.strongInductionOn generalizing A with
  | _ T ih =>
    rcases le_or_gt (loss c T) (1/2) with hl|hl
    · refine ⟨1,?_,by simpa using half_selection hs ht hl A⟩
      rw [Nat.cast_one]
      linarith [show 0 ≤ loss c T from loss_nonneg]
    obtain ⟨U,hU,h₁,h₂⟩ := packet ht hl
    obtain ⟨B,hB,hb,hc⟩ := half_selection hs (fun q hq => ht q (hU hq)) h₂ A
    have hpos : 0 < U.card := by
      by_contra! hz
      have he := card_eq_zero.mp (by omega : U.card=0)
      rw [he] at h₁
      norm_num [loss] at h₁
    have hcard := card_sdiff_add_card_eq_card hU
    have hl' : T \ U ⊂ T := ssubset_iff_of_subset sdiff_subset |>.mpr (by
      obtain ⟨q,hq⟩ := card_pos.mp hpos
      exact ⟨q,hU hq,fun h => (mem_sdiff.mp h).2 hq⟩)
    obtain ⟨k,hk,C,hC,he,hh⟩ := ih _ hl' (fun q hq => ht q (mem_sdiff.mp hq).1) B
    refine ⟨k+1,?_,C,hC.trans hB,?_,?_⟩
    · have hu : loss c (T \ U) + loss c U = loss c T := sum_sdiff hU
      rw [Nat.cast_succ]
      linarith
    · calc
        _ ≤ 2*s^U.card*(2^k*s^(T \ U).card*C.card) := hb.trans (Nat.mul_le_mul_left _ he)
        _ = 2^(k+1)*s^((T \ U).card+U.card)*C.card := by rw [pow_add s,pow_succ]; ring
        _ = _ := by rw [hcard]
    · intro q hq
      by_cases e : q ∈ U
      · exact (hc q e).subset hC
      exact hh q (mem_sdiff.mpr ⟨hq,e⟩)

end LocalTransfer.Dyadic.Profile.Cost
