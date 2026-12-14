module
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Choose

/-!
# Unit-weighted zero sums

The weights are natural representatives of invertible residues.
Combine local certificates over coprime factors using a linear
combination of the weights.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Words

open Finset
open scoped Classical

variable {ι : Type*} {S T U : Finset ι} {a b : ι → ℕ} {i j : ι} {m n p e : ℕ}

def Relation (S : Finset ι) (a : ι → ℕ) (n : ℕ) : Prop :=
  ∃ c : ι → ℕ, (∀ i ∈ S, (c i).Coprime n) ∧ n ∣ ∑ i ∈ S, a i*c i

lemma Relation.plain (hs : n ∣ ∑ i ∈ S, a i) : Relation S a n :=
  ⟨fun _ => 1,fun _ _ => Nat.coprime_one_left _,by simpa using hs⟩

theorem Relation.combine (hm : Relation S a m) (hn : Relation S a n)
    (hc : m.Coprime n) : Relation S a (m*n) := by
  obtain ⟨u,hu,hd⟩ := hm
  obtain ⟨v,hv,he⟩ := hn
  refine ⟨fun i => u i*n+v i*m,fun i hi => ?_,?_⟩
  · change (u i*n+v i*m).Coprime (m*n)
    apply Nat.Coprime.mul_right
    · rw [Nat.coprime_add_mul_right_left]
      exact (hu i hi).mul_left hc.symm
    · rw [add_comm,Nat.coprime_add_mul_right_left]
      exact (hv i hi).mul_left hc
  · simp only [mul_add,← mul_assoc,sum_add_distrib,← sum_mul]
    exact hc.mul_dvd_of_dvd_of_dvd
      (dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_left ..))
      (dvd_add (dvd_mul_left ..) (dvd_mul_of_dvd_left he _))

lemma Relation.scale (ha : Relation S a n) (he : ∀ i ∈ S, b i = m*a i) :
    Relation S b n := by
  obtain ⟨c,hc,hd⟩ := ha
  refine ⟨c,hc,?_⟩
  have hh : (∑ i ∈ S, b i*c i) = m*∑ i ∈ S, a i*c i := by
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by rw [he i hi,mul_assoc]
  rw [hh]
  exact dvd_mul_of_dvd_right hd _

private lemma split_prod {D : Finset ℕ} {F : ℕ → ℕ}
    (hc : ∀ p ∈ D, ∀ q ∈ D, p ≠ q → (F p).Coprime (F q))
    (he : ∀ p ∈ D, Relation S a (F p)) : Relation S a (∏ p ∈ D, F p) := by
  induction D using Finset.induction_on with
  | empty => exact .plain (by simp)
  | @insert p D hp ih =>
    have ht : D ⊆ insert p D := subset_insert ..
    rw [prod_insert hp]
    apply (he p (mem_insert_self ..)).combine
      (ih (fun q hq r hr => hc q (ht hq) r (ht hr)) (fun q hq => he q (ht hq)))
    have hu (q : ℕ) (hq : q ∈ D) : (F p).Coprime (F q) :=
      hc _ (mem_insert_self ..) _ (ht hq) (by rintro rfl; contradiction)
    clear he hc ih hp ht
    induction D using Finset.induction_on with
    | empty => simp
    | @insert q T hq ih =>
      rw [prod_insert hq]
      exact (hu _ (mem_insert_self ..)).mul_right (ih fun _ h => hu _ (mem_insert_of_mem h))

theorem Relation.local_global (hn : n ≠ 0)
    (he : ∀ p ∈ n.primeFactors, Relation S a (p ^ n.factorization p)) :
    Relation S a n := by
  have hh : Relation S a (∏ p ∈ n.primeFactors, p ^ n.factorization p) :=
    split_prod (F := fun p => p ^ n.factorization p)
      (fun p hp q hq h => Nat.coprime_pow_primes _ _
        (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hq).1 h) he
  have hm : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n :=
    Nat.prod_factorization_pow_eq_self hn
  rwa [hm] at hh

end LocalTransfer.Dyadic.Profile.Words
