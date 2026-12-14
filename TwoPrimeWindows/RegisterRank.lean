module
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Abel
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Counting generators by the size of the subgroup killed by a prime

For a finite list in an additive group, reduce coefficients modulo p.
If no relation has a coefficient prime to p, the translates by the
p-multiples of the generated subgroup are disjoint. Counting them
compares the length of the list with the p-torsion of the subgroup.
-/
@[expose] public section
noncomputable section
namespace LocalTransfer.Dyadic.Profile.Registers

open Finset
open scoped Classical

variable {G : Type*} [AddCommGroup G] {ι : Type*}
  {S : Finset ι} {x : ι → G} {p d : ℕ} {L : AddSubgroup G}

/-- Elements of L killed by p. The count is taken inside the ambient group. -/
def killed (p : ℕ) (L : AddSubgroup G) : ℕ :=
  Nat.card {u : G // u ∈ L ∧ p • u = 0}

/-- Integer linear combinations with a finite index set. -/
def combine (S : Finset ι) (x : ι → G) : (ι → ℤ) →+ G where
  toFun z := ∑ i ∈ S, z i • x i
  map_zero' := by simp
  map_add' z w := by simp [add_smul, sum_add_distrib]

lemma combine_apply (S : Finset ι) (x : ι → G) (z : ι → ℤ) :
    combine S x z = ∑ i ∈ S, z i • x i := rfl

private lemma digits {a b : Fin p} (h : (p : ℤ) ∣ (a.val : ℤ) - b.val) : a = b := by
  have hh : (b.val : ℤ) ≡ (a.val : ℤ) [ZMOD (p : ℤ)] := Int.modEq_iff_dvd.mpr h
  change (b.val : ℤ) % p = (a.val : ℤ) % p at hh
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hh
  exact Fin.ext (by omega)

private def digit (S : Finset ι) (v : S → Fin p) (i : ι) : ℤ :=
  if h : i ∈ S then (v ⟨i,h⟩).val else 0

private lemma distinct_digits (f : (ι → ℤ) →+ G)
    (hn : ∀ z, f z = 0 → ∀ i ∈ S, (p : ℤ) ∣ z i)
    (v w : S → Fin p) (a b : ι → ℤ)
    (he : f (digit S v) + p • f a = f (digit S w) + p • f b) : v = w := by
  let z := digit S v - digit S w + p • (a - b)
  have hz : f z = 0 := by
    simp only [z, map_add, map_sub, map_nsmul, smul_sub]
    rw [show f (digit S v) = f (digit S w) + p • f b - p • f a from
      eq_sub_of_add_eq he]
    abel
  funext i
  apply digits
  have hd := hn z hz i.val i.property
  simp only [z, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, digit,
    dite_eq_left i.property, nsmul_eq_mul] at hd
  obtain ⟨k,hk⟩ := hd
  exact ⟨k-(a i-b i),by linarith only [hk]⟩

/-- A list with no relation containing a unit coefficient modulo p
has at most one generator per dimension of the p-torsion. -/
theorem independent_le [Finite G] (hp : 1 < p)
    (hL : (combine S x).range ≤ L) (hc : killed p L ≤ p^d)
    (hn : ∀ z, combine S x z = 0 → ∀ i ∈ S, (p : ℤ) ∣ z i) : S.card ≤ d := by
  let f := combine S x
  let H := f.range
  let m := nsmulAddMonoidHom (α := H) p
  let F : (S → Fin p) × m.range → H :=
    fun v => f.rangeRestrict (digit S v.1) + v.2.val
  have hi : Function.Injective F := by
    rintro ⟨v,a⟩ ⟨w,b⟩ he
    change f.rangeRestrict (digit S v) + a.val = f.rangeRestrict (digit S w) + b.val at he
    have he' := congrArg (fun u : H => u.val) he
    obtain ⟨a',ha⟩ := AddMonoidHom.mem_range.mp a.property
    obtain ⟨b',hb⟩ := AddMonoidHom.mem_range.mp b.property
    obtain ⟨r,rfl⟩ := f.rangeRestrict_surjective a'
    obtain ⟨s,rfl⟩ := f.rangeRestrict_surjective b'
    rw [← ha, ← hb] at he'
    have hw : v = w := distinct_digits f hn v w r s he'
    subst w
    exact Prod.ext rfl (Subtype.ext (add_left_cancel he))
  have hbound := Nat.card_le_card_of_injective F hi
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fin,
    show Nat.card S = S.card by rw [Nat.card_eq_fintype_card,Fintype.card_coe]] at hbound
  have hh : Nat.card H = Nat.card m.ker * Nat.card m.range := by
    rw [← AddSubgroup.index_ker m,AddSubgroup.card_mul_index]
  rw [hh] at hbound
  have hu : Nat.card m.ker ≤ killed p L := by
    let J : m.ker → {u : G // u ∈ L ∧ p • u = 0} := fun u =>
      ⟨u.val.val,hL u.val.property,congrArg (fun v : H => v.val)
        (AddMonoidHom.mem_ker.mp u.property)⟩
    exact Nat.card_le_card_of_injective J fun _ _ e =>
      Subtype.ext (Subtype.ext (congrArg (fun z : {u : G // u ∈ L ∧ p • u = 0} => z.val) e))
  by_contra! hlt
  exact (Nat.pow_lt_pow_right hp hlt).not_ge
    ((Nat.le_of_mul_le_mul_right hbound Nat.card_pos).trans (hu.trans hc))

end LocalTransfer.Dyadic.Profile.Registers
