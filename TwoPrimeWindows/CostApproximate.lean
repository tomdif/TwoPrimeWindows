module
public import TwoPrimeWindows.CostGainBound
public import TwoPrimeWindows.CostRecovery

/-!
# A log-log lower bound from partial recovery

Every sufficiently late power interval needs just one test for
which the possible small displacements are restricted. The residue
itself can still be undetermined.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Cost

open Finset
open scoped Classical

def PowerCapture (s K : ℕ) (Q : Set ℕ) (a : ℤ) (M L : ℕ) : Prop :=
  ∃ Z, ∀ X ≥ Z, ∃ p ∈ Q, X < p ∧ p ≤ X^L ∧ Captures s K Q a M p (X^L)

def PowerNarrow (s K : ℕ) (Q : Set ℕ) (a : ℤ) (M L : ℕ) : Prop :=
  ∃ Z, ∀ X ≥ Z, ∃ p ∈ Q, X < p ∧ p ≤ X^L ∧ Narrow s K Q a M p (X^L)

variable {Q : Set ℕ} {s K L M : ℕ} {a : ℤ}

lemma PowerReads.narrow (h : PowerReads s Q a M L) (hs : 2 ≤ s) (hk : 0 < K) :
    PowerNarrow s K Q a M L := by
  obtain ⟨Z,hZ⟩ := h
  refine ⟨Z,fun X hx => ?_⟩
  obtain ⟨p,hp,hl,hu,he⟩ := hZ X hx
  exact ⟨p,hp,hl,hu,he.narrow hs (Nat.zero_lt_of_lt hl) hk⟩

lemma PowerNarrow.capture (h : PowerNarrow s K Q a M L) (hs : 2 ≤ s) :
    PowerCapture s K Q a M L := by
  obtain ⟨Z,hZ⟩ := h
  refine ⟨max Z (Arc.denom s K*(s*a.natAbs)),fun X hx => ?_⟩
  obtain ⟨hz,hw⟩ := max_le_iff.mp hx
  obtain ⟨p,hp,hl,hu,he⟩ := hZ X hz
  exact ⟨p,hp,hl,hu,he.capture hs (hw.trans hl.le)⟩

lemma PowerCapture.bands (h : PowerCapture s K Q a M L) (hl : 2 ≤ L) (hk : 0 < K) :
    ∃ B ≥ 2, ∀ X ≥ B, ∃ i, X < B^(L^(i+1)) ∧ Gains s Q a M X ((s*K)^i) ((s*K-1)^i) := by
  obtain ⟨Z,hZ⟩ := h
  let B := max Z 2
  have hb : 2 ≤ B := le_max_right ..
  have hp : 0 < L := by omega
  have hg (i : ℕ) : B ≤ B^(L^i) := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < B) (show 1 ≤ L^i from Nat.pow_pos hp)
  have hr (i : ℕ) : Gains s Q a M (B^(L^i)) ((s*K)^i) ((s*K-1)^i) := by
    induction i with
    | zero => simp only [pow_zero]; exact .start _
    | succ i ih =>
      obtain ⟨p,hp,hi,hu,hp'⟩ := hZ _ ((le_max_left ..).trans (hg i))
      rw [pow_succ L,pow_mul,pow_succ (s*K),pow_succ (s*K-1)]
      exact ih.step hp hi hu hk hp'
  refine ⟨B,hb,fun X hx => ?_⟩
  have he : ∃ i : ℕ, X < B^(L^(i+1)) := by
    have ht : X < L^(X+1) := X.lt_two_pow_self.trans_le
      ((Nat.pow_le_pow_left hl _).trans (Nat.pow_le_pow_right hp (Nat.le_succ _)))
    exact ⟨X,ht.trans ((L^(X+1)).lt_two_pow_self.trans_le (Nat.pow_le_pow_left hb _))⟩
  refine ⟨Nat.find he,Nat.find_spec he,(hr _).extend ?_⟩
  cases eq : Nat.find he with
  | zero => simpa using hx
  | succ i => exact le_of_not_gt (Nat.find_min he (show i < Nat.find he by omega))

theorem PowerCapture.lower (h : PowerCapture s K Q a M L) (hl : 2 ≤ L) (hk : 0 < K)
    (ha : Isolated s Q a M) (hs : 2 ≤ s) (pos : ∀ q ∈ Q, 0 < q) (e : ℕ) :
    ∃ C B Z : ℕ, 2 ≤ B ∧ ∀ X ≥ Z, ∃ i : ℕ, X < B^(L^(i+1)) ∧
      (X*(s*K)^i)^e ≤ C*(count Q X+1)*((s*K-1)^i*s^count Q X)^e := by
  obtain ⟨B,hb,hB⟩ := h.bands hl hk
  obtain ⟨C,Z,hZ⟩ := ha.gains hs pos e
  refine ⟨C,B,max Z B,hb,fun X hx => ?_⟩
  obtain ⟨i,hi,hr⟩ := hB X ((le_max_right ..).trans hx)
  exact ⟨i,hi,hZ X ((le_max_left ..).trans hx) _ _ hr⟩

end LocalTransfer.Dyadic.Profile.Cost
