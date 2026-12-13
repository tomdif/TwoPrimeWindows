module
public import TwoPrimeWindows.CostPowerGap
public import TwoPrimeWindows.PairedSchedule

/-!
# The schedule belongs to the class with a cut in every square interval

The intermediate ends of each block are essential here. The full
cycles alone would have gaps much larger than any fixed power.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Paired

open _root_.LocalTransfer.Dyadic.Profile.Tree

variable {s c i j X : ℕ} {S : Series s}

lemma prefix_dvd (S : Series s) (h : i ≤ j) : S.cut i ∣ S.cut j := by
  induction j,h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j _ ih => exact dvd_trans ih (S.segment j).span

lemma cut_from_list {p : ℕ} (hp : p ∈ S.tests i) (hd : S.cut i ∣ p)
    (hr : ∀ q ∈ S.tests i, q ≤ p → q ∣ p) : Cost.Cut S.moduli p := by
  refine ⟨.inr ⟨i,hp⟩,fun q hq hl => ?_⟩
  rcases hq with he|⟨j,hj⟩
  · rw [he]
    exact dvd_trans (prefix_dvd S (Nat.zero_le i)) hd
  rcases lt_trichotomy j i with h|h|h
  · exact dvd_trans ((S.segment j).holds q hj).2.1 (dvd_trans (prefix_dvd S h) hd)
  · exact hr _ (h ▸ hj) hl
  · have hh := (S.test_bounds hp).2.1.trans (S.increasing.monotone h)
    exact ((S.test_bounds hj).1.not_ge (hl.trans hh)).elim

private lemma large (hi : 4 ≤ i) : 4*i ≤ 2^i := by
  induction i,hi using Nat.le_induction with
  | base => decide
  | succ i hi ih => rw [pow_succ]; omega

lemma Plan.bridge (p : Plan s c S) (hs : 3 ≤ s) (hi : Nat.clog 2 s*c+4 ≤ i) :
    2^(Nat.clog 2 s*c+i)*(2*(i+1)) ≤ S.cut i := by
  have hf : 2*(i+1) ≤ 2^(i+1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ i.lt_two_pow_self
  apply (Nat.mul_le_mul_left _ hf).trans
  rw [← pow_add]
  have hg := large (show 4 ≤ i by omega)
  cases i with
  | zero => omega
  | succ j =>
    apply le_trans _ (p.cycle j).growth
    apply (Nat.pow_le_pow_left (show 2 ≤ s by omega) _).trans
    exact Nat.pow_le_pow_right (by omega)
      ((show Nat.clog 2 s*c+j.succ+(j.succ+1) ≤ 2^j.succ by omega).trans
        (Nat.pow_le_pow_right (by decide) j.lt_two_pow_self))

theorem Plan.power_cuts (p : Plan s c S) (hs : 3 ≤ s) :
    Cost.PowerCuts S.moduli 2 := by
  let J := Nat.clog 2 s*c+4
  refine ⟨S.cut J,fun X hx => ?_⟩
  obtain ⟨i,hi,ht⟩ := S.locate ((S.increasing.monotone (Nat.zero_le _)).trans hx)
  have hj : J ≤ i := by
    by_contra! hn
    exact ht.not_ge ((S.increasing.monotone hn).trans hx)
  obtain ⟨q,hq,h₁,h₂,hd,hr⟩ := (p.cycle i).near (p.bridge hs hj) X hi ht
  exact ⟨q,cut_from_list hq hd hr,h₁,h₂⟩

/-- The upper bound in the class where the converse applies. -/
theorem power_schedule (hs : 3 ≤ s) :
    ∃ Q : Set ℕ, (∀ q ∈ Q, 0 < q) ∧ Cofinal Q ∧ Cost.PowerCuts Q 2 ∧
      (∀ x : Profile, EventuallyOutside s Q x ↔ ∃ a, x.ordinary a) ∧
      ∀ X : ℕ, 0 < X → ∀ k : ℕ, 0 < k → X < s^(2^k) →
        s^(Cost.count Q X) ≤ s^((4*fee s (depth s)+1)*k)*X := by
  obtain ⟨S,p⟩ := schedule hs (c:=depth s) rfl
  exact ⟨S.moduli,S.positive,S.cofinal,p.power_cuts hs,S.recognition hs,
    fun _ hx _ hk hX => p.price hs hx hk hX⟩

end LocalTransfer.Dyadic.Profile.Paired
