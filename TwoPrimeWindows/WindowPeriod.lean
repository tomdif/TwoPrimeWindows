module
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-!
# Counting intersections of periodic windows

The phase a advances the input t by a steps. A window consists of
the residues from 1 through d modulo q. Advancing by one subtracts
the last endpoint and adds zero. A complete period gives every
cyclic shift the same total weight.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Windows

open Finset
open scoped Classical

/-- One block of d consecutive ones in a word of period q. -/
def block (q d t : ℕ) : ℤ := if 0 < t%q ∧ t%q ≤ d then 1 else 0

/-- The change when the phase advances by one step. -/
def endpoint (q d t : ℕ) : ℤ :=
  (if t%q = 0 then 1 else 0) - (if t%q = d then 1 else 0)

variable {d q t P : ℕ}

lemma block_nonneg (q d t : ℕ) : 0 ≤ block q d t := by
  unfold block
  split <;> decide

lemma block_one (hd : 0 < d) (hu : d < q) : block q d 1 = 1 := by
  simp [block,Nat.mod_eq_of_lt (show 1 < q by omega),hd.ne']

theorem step (hd : 0 < d) (hu : d < q) (t : ℕ) :
    block q d (t+1) - block q d t = endpoint q d t := by
  have h := Nat.mod_lt t (show 0 < q by omega)
  have hm : (t+1)%q = (t%q+1)%q := by simp
  unfold block endpoint
  rw [hm]
  by_cases he : t%q+1 = q
  · rw [he,Nat.mod_self]
    split_ifs <;> omega
  · rw [Nat.mod_eq_of_lt (show t%q+1 < q by omega)]
    split_ifs <;> omega

/-- A sum over a whole period can start anywhere. -/
lemma rotate (f : ℕ → ℤ) (hp : ∀ n, f (P+n) = f n) (a : ℕ) :
    ∑ t ∈ range P, f (a+t) = ∑ t ∈ range P, f t := by
  apply add_left_cancel (a := ∑ t ∈ range a, f t)
  rw [← sum_range_add,add_comm a P,sum_range_add,add_comm]
  exact congrArg (· + ∑ t ∈ range P, f t) (sum_congr rfl fun n _ => hp n)

lemma mod_add (h : q ∣ P) (t : ℕ) : (P+t)%q = t%q := by
  simpa using (show (P+t)%q = (0+t)%q from
    (Nat.modEq_zero_iff_dvd.mpr h).add_right t)

theorem block_sum (hu : d < q) (t : ℕ) :
    ∑ a ∈ range q, block q d (t+a) = (d:ℤ) := by
  rw [rotate _ (fun n => by simp only [block,mod_add (dvd_refl q)])]
  calc
    _ = ∑ a ∈ range q, if 0 < a ∧ a ≤ d then (1:ℤ) else 0 := by
      exact sum_congr rfl fun a ha => by simp only [block,Nat.mod_eq_of_lt (mem_range.mp ha)]
    _ = d := by
      rw [sum_boole,show {a ∈ range q | 0 < a ∧ a ≤ d} = range (d+1) \ {0} from ?_]
      · simp [card_sdiff_of_subset (show ({0}:Finset ℕ) ⊆ range (d+1) by simp)]
      · ext a
        simp
        omega

variable {ι : Type*} {S T : Finset ι}

/-- P is a common period, and every window is nonempty and proper. -/
structure Valid (S : Finset ι) (q d : ι → ℕ) (P : ℕ) : Prop where
  pos : 0 < P
  size : ∀ i ∈ S, 0 < d i
  lt : ∀ i ∈ S, d i < q i
  dvd : ∀ i ∈ S, q i ∣ P

variable {q d : ι → ℕ}

lemma Valid.period (h : Valid S q d P) {i : ι} (hi : i ∈ S) : 0 < q i :=
  (h.size i hi).trans (h.lt i hi)

lemma Valid.sub (h : Valid S q d P) (ht : T ⊆ S) : Valid T q d P :=
  ⟨h.pos, fun i hi => h.size i (ht hi), fun i hi => h.lt i (ht hi),
    fun i hi => h.dvd i (ht hi)⟩

/-- Joint intersection count over the given common period. -/
def hits (S : Finset ι) (q d : ι → ℕ) (P : ℕ) (a : ι → ℕ) : ℤ :=
  ∑ t ∈ range P, ∏ i ∈ S, block (q i) (d i) (t+a i)

/-- Every simultaneous choice of phases has the same count. -/
def Flat (S : Finset ι) (q d : ι → ℕ) (P : ℕ) : Prop :=
  ∀ a b, hits S q d P a = hits S q d P b

/-- Only compare phases zero and one in each position. -/
def Binary (S : Finset ι) (q d : ι → ℕ) (P : ℕ) : Prop :=
  ∀ a b, (∀ i, a i ≤ 1) → (∀ i, b i ≤ 1) → hits S q d P a = hits S q d P b

/-- There is an edge from i to j if j prevents averaging out i. -/
def Edge (q d : ι → ℕ) (i j : ι) : Prop :=
  i ≠ j ∧ ¬ Nat.gcd (q i) (q j) ∣ d i

def Sink (S : Finset ι) (q d : ι → ℕ) (i : ι) : Prop :=
  ∀ j ∈ S, ¬ Edge q d i j

/-- A finite directed graph is acyclic precisely when every nonempty
induced subgraph contains a sink. -/
def Acyclic (S : Finset ι) (q d : ι → ℕ) : Prop :=
  ∀ T ⊆ S, T.Nonempty → ∃ i ∈ T, Sink T q d i

lemma Acyclic.sub (ha : Acyclic S q d) (ht : T ⊆ S) : Acyclic T q d :=
  fun _ he => ha _ (he.trans ht)

end LocalTransfer.Dyadic.Profile.Windows
