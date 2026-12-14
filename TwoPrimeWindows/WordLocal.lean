module
public import TwoPrimeWindows.WordRelation

/-!
# Local changes of weights

At an odd prime two unit entries suffice. At two one unit entry
and even total suffice. The pivot step uses no division in a
residue ring.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Words

open Finset
open scoped Classical

variable {ι : Type*} {S T U : Finset ι} {a b : ι → ℕ} {i j : ι} {m n p e : ℕ}

private lemma pivot (hp : p.Prime) (hi : i ∈ S) (ha : ¬ p ∣ a i)
    (hc : ∀ j ∈ S.erase i, ¬ p ∣ b j)
    (hs : ¬ p ∣ ∑ j ∈ S.erase i, a j*b j) : Relation S a (p^e) := by
  by_cases he : e = 0
  · exact .plain (by simp [he])
  let R := ∑ j ∈ S.erase i, a j*b j
  let c := fun j => if j = i then (p^e-1)*R else b j*a i
  have hn : 0 < p^e := Nat.pow_pos hp.pos
  have hu : ¬ p ∣ p^e-1 := by
    intro hd
    apply hp.not_dvd_one
    rw [Nat.dvd_add_iff_right hd,Nat.sub_add_cancel hn]
    exact dvd_pow_self _ he
  refine ⟨c,fun j hj => ?_,?_⟩
  · apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    by_cases hj' : j = i
    · rw [show c j = (p^e-1)*R by simp [c,hj'],hp.dvd_mul]
      exact not_or.mpr ⟨hu,hs⟩
    · rw [show c j = b j*a i by simp [c,hj'],hp.dvd_mul]
      exact not_or.mpr ⟨hc j (mem_erase.mpr ⟨hj',hj⟩),ha⟩
  · have hr : ∑ j ∈ S.erase i, a j*c j = R*a i := by
      unfold R
      rw [sum_mul]
      apply sum_congr rfl
      intro j hj
      simp only [c,(mem_erase.mp hj).1,↓reduceIte,mul_assoc]
    rw [← add_sum_erase _ _ hi,hr,show c i = (p^e-1)*R by simp [c]]
    refine ⟨R*a i,?_⟩
    calc
      _ = (p^e-1+1)*(R*a i) := by ring
      _ = _ := by rw [Nat.sub_add_cancel hn]

theorem odd (hp : p.Prime) (ho : p ≠ 2) (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
    (ha : ¬ p ∣ a i) (hb : ¬ p ∣ a j) : Relation S a (p^e) := by
  by_cases hs : p ∣ ∑ k ∈ S.erase i, a k
  · let b := fun k => 1 + if k = j then 1 else 0
    have ht : j ∈ S.erase i := mem_erase.mpr ⟨hij.symm,hj⟩
    apply pivot (b:=b) hp hi ha
    · intro k _
      apply Nat.not_dvd_of_pos_of_lt
      · simp [b]
      · have := hp.two_le
        unfold b
        split <;> omega
    · have he : (∑ k ∈ S.erase i, a k*b k) = (∑ k ∈ S.erase i, a k)+a j := by
        simp [b,mul_add,mul_ite,sum_add_distrib,ht]
      rw [he,← Nat.dvd_add_iff_right hs]
      exact hb
  · apply pivot (b:=fun _ => 1) hp hi ha
    · exact fun _ _ => hp.not_dvd_one
    · simpa using hs

theorem even (hi : i ∈ S) (ha : ¬ 2 ∣ a i) (hs : 2 ∣ ∑ j ∈ S, a j) :
    Relation S a (2^e) := by
  apply pivot (b:=fun _ => 1) Nat.prime_two hi ha
  · exact fun _ _ => Nat.prime_two.not_dvd_one
  · simp only [mul_one]
    intro he
    rw [← add_sum_erase S _ hi,← Nat.dvd_add_iff_left he] at hs
    exact ha hs

end LocalTransfer.Dyadic.Profile.Words
