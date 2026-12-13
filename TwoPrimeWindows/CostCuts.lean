module
public import TwoPrimeWindows.SecondOrder

/-!
# A rate from divisibility of prefixes

When p is tested and divisible by every earlier test, a representative
in the allowed arc at p is automatically small enough for all later
tests. The finite witness can then stop at p itself.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Cost

open Finset
open scoped Classical

variable {Q : Set ℕ} {s p q X Y Z L M : ℕ} {a b : ℤ}

/-- A tested modulus that is the least common multiple of its prefix. -/
def Cut (Q : Set ℕ) (p : ℕ) : Prop := p ∈ Q ∧ ∀ q ∈ Q, q ≤ p → q ∣ p

noncomputable def cuts (Q : Set ℕ) (Z X : ℕ) :=
  (late Q Z X).filter (Cut Q)

@[simp] lemma mem_cuts : p ∈ cuts Q Z X ↔ Z < p ∧ p ≤ X ∧ Cut Q p := by
  simp only [cuts,mem_filter,mem_late]
  unfold Cut
  tauto

/-- The moduli in a rigid schedule determine every congruence. -/
theorem determine_modulus (pos : ∀ q ∈ Q, 0 < q)
    (hr : Rigid s Q) (hm : 0 < M) :
    ∃ L, ∀ b : ℤ, (∀ q ∈ Q, q ≤ L → (q:ℤ) ∣ b) → (M:ℤ) ∣ b := by
  by_contra! h
  choose v hv using h
  obtain ⟨x,hx⟩ := residue_cluster v
  have hzero (q : ℕ) (hq : q ∈ Q) : x.represents q 0 := by
    obtain ⟨k,hk,he⟩ := hx q (pos q hq) q
    unfold represents at *
    simpa using dvd_sub he ((hv k).1 q hq hk)
  have hout (q : ℕ) (hq : q ∈ Q) : Radix.outsideAt x s q :=
    ⟨0,hzero q hq,by simp⟩
  obtain ⟨a,ha⟩ := hr x hout
  obtain ⟨z,m,hi⟩ := isolation pos hr
  obtain ⟨q,hq,hle⟩ := hi.unbounded pos a.natAbs
  have he : a = 0 := by
    by_contra hn
    have hd := (ha q (pos q hq)).diff (hzero q hq)
    have hle' := Int.natAbs_le_of_dvd_ne_zero hd (by omega)
    omega
  obtain ⟨k,_,hk⟩ := hx M hm 0
  exact (hv k).2 (by simpa [he] using hk.diff (ha M hm))

lemma Small.congr (h : Small s 0 q a) (hd : (q:ℤ) ∣ b-a) : Small s 0 q b := by
  simpa using h.add_dvd hd

lemma Isolated.at_cut (ha : Isolated s Q a M) (hp : Cut Q p) (hm : M ∣ p)
    (hd : (M:ℤ) ∣ b-a)
    (hb : ∀ q ∈ Q, q ≤ p → Small s 0 q b) : (p:ℤ) ∣ b-a := by
  obtain ⟨z,hz,h⟩ := hb p hp.1 le_rfl
  have hpass : Pass s Q z := by
    intro q hq
    rcases le_or_gt q p with hl|hl
    · exact (hb q hq hl).congr (dvd_trans (by exact_mod_cast hp.2 q hq hl) hz)
    · exact ⟨z,by simp,by omega⟩
  have he := ha.unique z hpass (by
    simpa using dvd_add (dvd_trans (show (M:ℤ) ∣ p by exact_mod_cast hm) hz) hd)
  subst z
  simpa using dvd_neg.mpr hz

lemma Base.at_cut (ha : Base s Q a M Y) (hp : Cut Q p) (hm : M ∣ p)
    (hd : (M:ℤ) ∣ b-a)
    (hb : ∀ q ∈ Q, q ≤ p → Small s 0 q b) : (p:ℤ) ∣ b-a := by
  exact ha.toIsolated.at_cut hp hm hd hb

lemma Savings.extend {P : Finset ℕ} (h : Savings s Q a M Y L P)
    (hl : L ≤ X) : Savings s Q a M Y X P :=
  ⟨h.1.trans (late_mono hl),fun U hu => h.2 U (hl.trans hu)⟩

theorem Base.cut_savings (ha : Base s Q a M Y) (hs : 2 ≤ s)
    (hz : Y ≤ Z) (hm : ∀ p, Z < p → Cut Q p → M ∣ p) (X : ℕ) :
    Savings s Q a M Y X (cuts Q Z X) := by
  induction X with
  | zero =>
    have he : cuts Q Z 0 = ∅ := by
      ext q
      simp only [mem_cuts,notMem_empty,iff_false]
      omega
    rw [he]
    exact savings_empty ..
  | succ n ih =>
    by_cases h : Z < n+1 ∧ Cut Q (n+1)
    · have he : cuts Q Z (n+1) = insert (n+1) (cuts Q Z n) := by
        ext q
        simp only [mem_cuts,mem_insert]
        grind
      rw [he]
      have hy := hz.trans_lt h.1
      exact ih.step hs ha h.2.1 hy (Nat.lt_succ_self n) le_rfl
        (ha.of_prefix hy (fun _ => ha.at_cut h.2 (hm _ h.1 h.2)))
    · have he : cuts Q Z (n+1) = cuts Q Z n := by
        ext q
        simp only [mem_cuts]
        grind
      rw [he]
      exact ih.extend (Nat.le_succ _)

/-- Every sufficiently late cut contributes a factor of s/(s-1) to the
lower bound. Earlier cuts can be absorbed in a single constant. -/
theorem cut_rate (hs : 3 ≤ s) (pos : ∀ q ∈ Q, 0 < q)
    (hr : Rigid s Q) (ht : SummableTails Q) :
    ∃ C Z : ℕ, ∀ X ≥ Z, X*s^(cuts Q Z X).card <
      C*(s-1)^(cuts Q Z X).card * s^count Q X := by
  obtain ⟨a,m,ha⟩ := isolation pos hr
  obtain ⟨Y,hy,hY⟩ := ht (s*a.natAbs)
  have hb := ha.base pos hy
  obtain ⟨L,hL⟩ := determine_modulus pos hr hb.pos
  let Z := max L (2*Y)
  have hm (p : ℕ) (hp : Z < p) (hc : Cut Q p) : m*Y.factorial ∣ p := by
    have hl := (le_max_left L (2*Y)).trans hp.le
    exact_mod_cast hL p (fun q hq hq' => by exact_mod_cast hc.2 q hq (hq'.trans hl))
  refine ⟨4*s*(m*Y.factorial),Z,fun X hx => ?_⟩
  have hy' : 2*Y ≤ Z := le_max_right ..
  have he := hb.cut_savings (by omega : 2 ≤ s) (by omega : Y ≤ Z) hm X
  exact he.estimate (by omega) hb le_rfl (hy'.trans hx) (hY X)

end LocalTransfer.Dyadic.Profile.Cost
