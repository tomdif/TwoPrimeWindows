module
public import TwoPrimeWindows.CostReads
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat

/-!
# The largest recovered modulus

For any common period, enumerate the offsets from the anchor that survive.
The gcd of those offsets together with the period gives a single divisor
test for every possible target, including untested targets.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Cost

open Finset
open scoped Classical

variable {Q : Set ℕ} {s M X P p q : ℕ} {a b : ℤ}

def Survives (s : ℕ) (Q : Set ℕ) (a : ℤ) (M X : ℕ) (b : ℤ) : Prop :=
  (M:ℤ) ∣ b-a ∧ ∀ q ∈ Q, q ≤ X → Small s 0 q b

structure Common (Q : Set ℕ) (M X P : ℕ) : Prop where
  pos : 0 < P
  initial : M ∣ P
  tests : ∀ q ∈ Q, q ≤ X → q ∣ P

lemma Survives.translate {z : ℤ} (h : Survives s Q a M X b)
    (hp : Common Q M X P) (hd : (P:ℤ) ∣ z-b) :
    Survives s Q a M X z := by
  refine ⟨?_,fun q hq hl => (h.2 q hq hl).congr
    (dvd_trans (by exact_mod_cast hp.tests q hq hl) hd)⟩
  simpa using dvd_add (dvd_trans (show (M:ℤ) ∣ P by exact_mod_cast hp.initial) hd) h.1

noncomputable def offsets (s : ℕ) (Q : Set ℕ) (a : ℤ) (M X P : ℕ) :=
  (range P).filter fun i : ℕ => Survives s Q a M X (a+i)

noncomputable def known (s : ℕ) (Q : Set ℕ) (a : ℤ) (M X P : ℕ) : ℕ :=
  (insert P (offsets s Q a M X P)).gcd id

theorem recovers_iff_dvd (hp : Common Q M X P) (ha : Survives s Q a M X a) :
    Recovers s Q a M p X ↔ p ∣ known s Q a M X P := by
  unfold known
  rw [Finset.dvd_gcd_iff]
  constructor
  · intro hr i hi
    have he : Survives s Q a M X (a+i) := by
      rcases mem_insert.mp hi with rfl|ht
      · exact ha.translate hp (by simp)
      exact (mem_filter.mp ht).2
    have h := hr _ he.1 he.2
    change p ∣ i
    exact Int.natCast_dvd_natCast.mp (by simpa using h)
  · intro hd b hb ht
    have hh : (0:ℤ) < P := by exact_mod_cast hp.pos
    let r := ((b-a) % (P:ℤ)).toNat
    have hr : (r:ℤ) = (b-a) % (P:ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hh.ne')
    have hr' : r < P := by
      have := Int.emod_lt_of_pos (b-a) hh
      omega
    have hc : (P:ℤ) ∣ (a+r)-b := by
      rw [hr,Int.emod_def]
      exact ⟨-((b-a)/(P:ℤ)),by ring⟩
    have hz : Survives s Q a M X (a+r) :=
      Survives.translate ⟨hb,ht⟩ hp hc
    have h₁ : (p:ℤ) ∣ P := by exact_mod_cast (hd P (mem_insert_self ..) : p ∣ P)
    have h₂ : (p:ℤ) ∣ r := by
      exact_mod_cast (hd r (mem_insert_of_mem (mem_filter.mpr
        ⟨mem_range.mpr hr',hz⟩)) : p ∣ r)
    convert dvd_sub h₂ (dvd_trans h₁ hc) using 1
    ring

end LocalTransfer.Dyadic.Profile.Cost
