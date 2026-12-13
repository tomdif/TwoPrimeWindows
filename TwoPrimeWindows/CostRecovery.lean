module
public import TwoPrimeWindows.CostReads
public import TwoPrimeWindows.CostSubpower

/-!
# Price of recovering past residues with no reciprocal hypothesis

Count disjoint intervals by which at least one test inside the interval
is recovered. The exponent e can be arbitrarily large. The construction
of the enlarged modulus takes place before the cutoff X is chosen.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Cost

open Finset
open scoped Classical

variable {Q : Set ℕ} {s M e k L p X B i : ℕ} {a : ℤ}

/-- A lower bound at every sufficiently large cutoff. The number of
chosen intervals and the intervals themselves may depend on the cutoff. -/
theorem Isolated.recovery (ha : Isolated s Q a M) (hs : 2 ≤ s)
    (pos : ∀ q ∈ Q, 0 < q) (e : ℕ) :
    ∃ C Z : ℕ, ∀ X ≥ Z, ∀ k, Reads s Q a M X k →
      (X*s^k)^e ≤ C*(count Q X+1)*((s-1)^k*s^count Q X)^e := by
  let c := s*a.natAbs
  let j := 8*e*c*c
  let Y := max (4*c) (2^j*c)
  let W := M*Y.factorial
  have hy : 4*c ≤ Y := le_max_left ..
  have hb := ha.base pos (show c ≤ Y by omega)
  have hg : ContainsSmall W (2^j*c) := by
    intro i hi he
    exact dvd_mul_of_dvd_right (Nat.dvd_factorial hi (he.trans (le_max_right ..))) _
  let K := (2*s*W)^e*2^(j+e+2)
  refine ⟨K*(s^Y)^e,2*Y,fun X hx k hr => ?_⟩
  obtain ⟨P,h₁,h₂,hP⟩ := hr.savings hs hb (dvd_mul_right ..)
  have hd : X*s^k ≤ X*s^P.card*s^Y := by
    rw [mul_assoc,← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h₂)
  have h := hP.estimate_any hs hb le_rfl hx hy (le_refl j) hg
  have hp : 0 < s-1 := by omega
  calc
    _ ≤ (X*s^P.card*s^Y)^e := Nat.pow_le_pow_left hd _
    _ = (X*s^P.card)^e * (s^Y)^e := by rw [mul_pow]
    _ ≤ K*(count Q X+1)*((s-1)^P.card*s^count Q X)^e * (s^Y)^e :=
      Nat.mul_le_mul_right _ h
    _ = K*(s^Y)^e*(count Q X+1)*((s-1)^P.card*s^count Q X)^e := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp h₁)) _)

/-- An unconditional lower estimate on N(X) for every rigid schedule,
including those with divergent reciprocal sum. -/
theorem rigid_subpower (hs : 2 ≤ s) (pos : ∀ q ∈ Q, 0 < q)
    (hr : Rigid s Q) (e : ℕ) :
    ∃ C Z : ℕ, ∀ X ≥ Z, X^e ≤ C*(count Q X+1)*(s^count Q X)^e := by
  obtain ⟨a,M,ha⟩ := isolation pos hr
  obtain ⟨C,Z,h⟩ := ha.recovery hs pos e
  exact ⟨C,Z,fun X hx => by simpa using h X hx 0 (.zero _)⟩

/-- Every late power interval contains a test whose residue can be
recovered by its right end, given the fixed initial congruence. -/
def PowerReads (s : ℕ) (Q : Set ℕ) (a : ℤ) (M L : ℕ) : Prop :=
  ∃ Z, ∀ X ≥ Z, ∃ p ∈ Q, X < p ∧ p ≤ X^L ∧ Recovers s Q a M p (X^L)

lemma PowerReads.bands (h : PowerReads s Q a M L) (hl : 2 ≤ L) :
    ∃ B ≥ 2, ∀ X ≥ B, ∃ i, X < B^(L^(i+1)) ∧ Reads s Q a M X i := by
  obtain ⟨Z,hZ⟩ := h
  let B := max Z 2
  have hb : 2 ≤ B := le_max_right ..
  have hp : 0 < L := by omega
  have hg (i : ℕ) : B ≤ B^(L^i) := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < B) (show 1 ≤ L^i from Nat.pow_pos hp)
  have hr (i : ℕ) : Reads s Q a M (B^(L^i)) i := by
    induction i with
    | zero => exact .zero _
    | succ i ih =>
      obtain ⟨p,hp,hi,hu,hp'⟩ := hZ _ ((le_max_left ..).trans (hg i))
      rw [pow_succ,pow_mul]
      exact ih.step hp hi hu hp'
  refine ⟨B,hb,fun X hx => ?_⟩
  have he : ∃ i : ℕ, X < B^(L^(i+1)) := by
    have ht : X < L^(X+1) := X.lt_two_pow_self.trans_le
      ((Nat.pow_le_pow_left hl _).trans (Nat.pow_le_pow_right hp (Nat.le_succ _)))
    exact ⟨X,ht.trans ((L^(X+1)).lt_two_pow_self.trans_le (Nat.pow_le_pow_left hb _))⟩
  refine ⟨Nat.find he,Nat.find_spec he,(hr _).extend ?_⟩
  cases eq : Nat.find he with
  | zero => simpa using hx
  | succ i => exact le_of_not_gt (Nat.find_min he (show i < Nat.find he by omega))

theorem PowerReads.lower (h : PowerReads s Q a M L) (hl : 2 ≤ L)
    (ha : Isolated s Q a M) (hs : 2 ≤ s) (pos : ∀ q ∈ Q, 0 < q) (e : ℕ) :
    ∃ C B Z : ℕ, 2 ≤ B ∧ ∀ X ≥ Z, ∃ i : ℕ, X < B^(L^(i+1)) ∧
      (X*s^i)^e ≤ C*(count Q X+1)*((s-1)^i*s^count Q X)^e := by
  obtain ⟨B,hb,hB⟩ := h.bands hl
  obtain ⟨C,Z,hZ⟩ := ha.recovery hs pos e
  refine ⟨C,B,max Z B,hb,fun X hx => ?_⟩
  obtain ⟨i,hi,hr⟩ := hB X ((le_max_right ..).trans hx)
  exact ⟨i,hi,hZ X ((le_max_left ..).trans hx) i hr⟩

lemma Recovers.more {R : Set ℕ} (h : Recovers s Q a M p X) (hu : Q ⊆ R) :
    Recovers s R a M p X :=
  fun b hb ht => h b hb (fun q hq hq' => ht q (hu hq) hq')

lemma PowerReads.more {R : Set ℕ} (h : PowerReads s Q a M L) (hu : Q ⊆ R) :
    PowerReads s R a M L := by
  obtain ⟨Z,hZ⟩ := h
  refine ⟨Z,fun X hx => ?_⟩
  obtain ⟨p,hp,hh,hi,hr⟩ := hZ X hx
  exact ⟨p,hu hp,hh,hi,hr.more hu⟩

lemma PowerCuts.reads (h : PowerCuts Q L) (ha : Isolated s Q a M)
    (pos : ∀ q ∈ Q, 0 < q) (hr : Rigid s Q) :
    PowerReads s Q a M L := by
  obtain ⟨Z,hZ⟩ := h
  obtain ⟨U,hU⟩ := determine_modulus pos hr ha.pos
  refine ⟨max Z U,fun X hx => ?_⟩
  obtain ⟨hz,hu⟩ := max_le_iff.mp hx
  obtain ⟨p,hp,hh,hi⟩ := hZ X hz
  have hd : M ∣ p := by
    exact_mod_cast hU p (fun q hq hq' => by exact_mod_cast hp.2 q hq (hq'.trans (hu.trans hh.le)))
  exact ⟨p,hp.1,hh,hi,Recovers.mono (show Recovers s Q a M p p from
    fun _ => ha.at_cut hp hd) (dvd_refl _) hi⟩

end LocalTransfer.Dyadic.Profile.Cost
