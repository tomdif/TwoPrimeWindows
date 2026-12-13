module
public import TwoPrimeWindows.TreeStage

/-!
# The infinite schedule and recognition by eventual avoidance

The input to stage i+1 already contains i! and the powers needed by
that stage. This gives cofinal divisibility of every sufficiently
late test, including the tests that bridge the stages.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Tree

open Finset
variable {s P i q : ℕ} {x : Profile} {Q : Set ℕ}

structure Schedule (s : ℕ) where
  cut : ℕ → ℕ
  tests : ℕ → Finset ℕ
  start : cut 0 = s^8
  stage : ∀ i, Stage s (i+1) i.factorial (cut i) (cut (i+1)) (tests i)

private def State (s i : ℕ) :=
  {p : ℕ // 0 < p ∧ s^(2*(2^(i+1)*2^(i+1)))*i.factorial ∣ p}

/-- A fixed schedule, independent of the input profile. -/
theorem exists_schedule (hs : 3 ≤ s) : Nonempty (Schedule s) := by
  have hs' : 0 < s := by omega
  have step (i : ℕ) (p : State s i) :
      ∃ t : State s (i+1), ∃ A, Stage s (i+1) i.factorial p.val t.val A := by
    obtain ⟨t,A,h⟩ := make_stage hs (Nat.succ_pos i) p.property.1 p.property.2
    have hd : s^(2*(2^(i+1+1)*2^(i+1+1)))*(i+1).factorial ∣ t := by
      rw [Nat.factorial_succ, Nat.mul_comm (i+1),
        show 2*(2^(i+1+1)*2^(i+1+1))=8*(2^(i+1)*2^(i+1)) by ring]
      exact h.next
    exact ⟨⟨t,h.pos,hd⟩,A,h⟩
  choose successor batch h using step
  let root : State s 0 := ⟨s^8,by positivity,by norm_num⟩
  let p : ∀ i : ℕ, State s i := Nat.rec root successor
  exact ⟨⟨fun i => (p i).val,fun i => batch i (p i),rfl,fun i => h i (p i)⟩⟩

def EventuallyOutside (s : ℕ) (Q : Set ℕ) (x : Profile) : Prop :=
  ∃ Y, ∀ q ∈ Q, Y ≤ q → Radix.outsideAt x s q

def Cofinal (Q : Set ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → ∃ Y, ∀ q ∈ Q, Y ≤ q → m ∣ q

lemma ordinary_pass {a : ℤ} (ha : x.ordinary a) (pos : ∀ q ∈ Q, 0 < q) :
    EventuallyOutside s Q x := by
  refine ⟨s*a.natAbs,fun q hq he => ⟨a,ha _ (pos q hq),?_⟩⟩
  rw [← Int.natAbs_natCast s,← Int.natAbs_mul] at he
  omega

/-- An endpoint at a multiple of s*q forces the zero residue at q. -/
lemma endpoints {r : ℕ} (hs : 0 < s) (hq : 0 < q) (hr : 0 < r) (hd : s*q ∣ r)
    (h : Radix.outsideAt x s r) (he : ¬Strict s r (x.value r)) :
    Strict s q (x.value q) := by
  obtain ⟨b,hb,h₁,h₂⟩ := h
  have hn : ¬ (-(r:ℤ) < s*b ∧ s*b < r) := by
    intro hx
    apply he
    exact ⟨b,by unfold represents at hb; simpa using dvd_neg.mpr hb,hx⟩
  have hq' := hb.down hq hr (dvd_trans (dvd_mul_left q s) hd)
  have hd' : (s:ℤ)*q ∣ (s:ℤ)*b := by
    have dvd : (s:ℤ)*q ∣ (r:ℤ) := by exact_mod_cast hd
    rcases (show (s:ℤ)*b=(r:ℤ) ∨ (s:ℤ)*b= -r by omega) with he'|he'
    · rwa [he']
    · rw [he']; exact dvd_neg.mpr dvd
  have hb' : (q:ℤ) ∣ b := (mul_dvd_mul_iff_left (by omega : (s:ℤ) ≠ 0)).mp hd'
  refine ⟨0,?_,by simp [hq]⟩
  unfold represents at hq'
  simpa using dvd_sub hb' hq'

theorem eventually_strict (hs : 0 < s) (pos : ∀ q ∈ Q, 0 < q)
    (co : Cofinal Q) (h : EventuallyOutside s Q x) :
    ∃ Y, ∀ q ∈ Q, Y ≤ q → Strict s q (x.value q) := by
  obtain ⟨L,hL⟩ := h
  by_contra! hn
  obtain ⟨q,hq,_,he⟩ := hn L
  obtain ⟨M,hM⟩ := co (s*q) (Nat.mul_pos hs (pos _ hq))
  obtain ⟨r,hr,hl,ht⟩ := hn (max L M)
  exact he (endpoints hs (pos _ hq) (pos _ hr) (hM r hr (by omega))
    (hL r hr (by omega)) ht)

/-- A sequence of finite lists with a common divisor growing at
least as i factorial. The entry condition allows the same signed
integer to be propagated from any sufficiently late list. -/
structure Series (s : ℕ) where
  cut : ℕ → ℕ
  tests : ℕ → Finset ℕ
  segment : ∀ i, Segment i.factorial (cut i) (cut (i+1)) (tests i)
  enter : ∀ i (x : Profile), clear x s (tests i) → ∃ a : ℤ, x.represents (cut (i+1)) a ∧
    s*a.natAbs < cut (i+1) ∧ ∀ z : ℤ, x.represents (cut i) z → s*z.natAbs < cut i → z = a

namespace Series

variable (S : Series s)

def moduli : Set ℕ := {q | q=S.cut 0 ∨ ∃ i, q ∈ S.tests i}

lemma positive (q : ℕ) (hq : q ∈ S.moduli) : 0 < q := by
  rcases hq with he|⟨i,h⟩
  · rw [he]; exact (S.segment 0).start
  · exact Nat.zero_lt_of_lt ((S.segment i).holds q h).1

lemma increasing : StrictMono S.cut := strictMono_nat_of_lt_succ fun i => (S.segment i).lt

lemma test_bounds (h : q ∈ S.tests i) : S.cut i < q ∧ q ≤ S.cut (i+1) ∧ i.factorial ∣ q := by
  obtain ⟨ha,hb,hc⟩ := (S.segment i).holds q h
  exact ⟨ha,Nat.le_of_dvd (S.segment i).pos hb,hc⟩

lemma cofinal : Cofinal S.moduli := by
  intro m hm
  refine ⟨S.cut m+1,fun q hq hle => ?_⟩
  rcases hq with he|⟨i,hi⟩
  · have hx := S.increasing.monotone (Nat.zero_le m)
    omega
  · obtain ⟨_,hu,hd⟩ := S.test_bounds hi
    have hmi : m ≤ i := by
      by_contra! h
      have hx := S.increasing.monotone (show i+1 ≤ m from h)
      omega
    exact dvd_trans (Nat.dvd_factorial hm hmi) hd

theorem recognition (hs : 3 ≤ s) (x : Profile) :
    EventuallyOutside s S.moduli x ↔ ∃ a, x.ordinary a := by
  constructor
  · intro h
    obtain ⟨Y,hY⟩ := eventually_strict (by omega) S.positive S.cofinal h
    have hh (i : ℕ) (hi : Y ≤ i) : clear x s (S.tests i) := by
      intro q hq
      have hl := S.increasing.id_le i
      exact hY q (.inr ⟨i,hq⟩) (hi.trans (hl.trans (S.test_bounds hq).1.le))
    obtain ⟨a,ha,hle,_⟩ := S.enter Y x (hh Y le_rfl)
    have all (i : ℕ) (hi : Y ≤ i) :
        x.represents (S.cut (i+1)) a ∧ s*a.natAbs < S.cut (i+1) := by
      induction i,hi using Nat.le_induction with
      | base => exact ⟨ha,hle⟩
      | succ i hi ih =>
        obtain ⟨b,hb,ht,he⟩ := S.enter (i+1) x (hh _ (by omega))
        rw [he a ih.1 ih.2]
        exact ⟨hb,ht⟩
    refine ⟨a,fun m hm => ?_⟩
    let i := max m Y
    have hd := (S.test_bounds (S.segment i).last).2.2
    exact (all i (le_max_right ..)).1.down hm (S.segment i).pos
      (dvd_trans (Nat.dvd_factorial hm (le_max_left ..)) hd)
  · rintro ⟨a,ha⟩
    exact ordinary_pass ha S.positive

end Series

namespace Schedule

variable (S : Schedule s)

def series : Series s :=
  ⟨S.cut,S.tests,fun i => (S.stage i).toSegment,fun i => (S.stage i).enter⟩

def moduli : Set ℕ := S.series.moduli

lemma positive (q : ℕ) (hq : q ∈ S.moduli) : 0 < q := S.series.positive q hq

lemma increasing : StrictMono S.cut := S.series.increasing

lemma test_bounds (h : q ∈ S.tests i) : S.cut i < q ∧ q ≤ S.cut (i+1) ∧ i.factorial ∣ q :=
  S.series.test_bounds h

lemma cofinal : Cofinal S.moduli := S.series.cofinal

theorem recognition (hs : 3 ≤ s) (x : Profile) :
    EventuallyOutside s S.moduli x ↔ ∃ a, x.ordinary a := S.series.recognition hs x

end Schedule
end LocalTransfer.Dyadic.Profile.Tree
