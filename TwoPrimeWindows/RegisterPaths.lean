module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-!
# Independent tests on all proper edge sets of a directed cycle

If edge i is present and the next one is absent, average over the
unused endpoint. Its only contribution is the common row sum of that
edge. This argument allows arbitrary functions with constant row sums.
-/
@[expose] public section
noncomputable section
namespace LocalTransfer.Dyadic.Profile.Registers.Cycle

open Finset
open scoped Classical

variable {ι A : Type*} [Fintype ι] [AddCommGroup A] [Fintype A]
  {ρ : Equiv.Perm ι} {S : Finset ι} {F : ι → A → A → ℤ} {k : ι → ℤ}

/-- A permutation with just one cycle, expressed using subsets. -/
def Connected (ρ : Equiv.Perm ι) : Prop :=
  ∀ S : Finset ι, S.Nonempty → S ≠ univ → ∃ i ∈ S, ρ i ∉ S

def count (ρ : Equiv.Perm ι) (S : Finset ι) (F : ι → A → A → ℤ) : ℤ :=
  ∑ x : ι → A, ∏ i ∈ S, F i (x i) (x (ρ i))

/-- Averaging over translations of an endpoint removes its one incident test. -/
theorem drop_edge (hk : ∀ i a, ∑ b, F i a b = k i) {i : ι}
    (hi : i ∈ S) (hj : ρ i ∉ S) :
    (Fintype.card A : ℤ) * count ρ S F = k i * count ρ (S.erase i) F := by
  let shift := fun h : A => Equiv.addRight (fun j : ι => if j = ρ i then h else 0)
  have hw (x : ι → A) (h : A) {j : ι} (hne : j ≠ ρ i) : shift h x j = x j := by
    change x j + (if j = ρ i then h else 0) = x j
    simp [hne]
  have hv (h : A) : count ρ S F =
      ∑ x : ι → A, ∏ j ∈ S, F j (shift h x j) (shift h x (ρ j)) := by
    symm
    exact Fintype.sum_equiv (shift h) _ _ fun _ => rfl
  rw [show (Fintype.card A : ℤ) * count ρ S F = ∑ _ : A, count ρ S F by simp]
  rw [sum_congr rfl (fun h _ => hv h)]
  rw [sum_comm, count, mul_sum]
  apply sum_congr rfl
  intro x _
  have hz (h : A) : (∏ j ∈ S, F j (shift h x j) (shift h x (ρ j))) =
      F i (x i) (x (ρ i) + h) * ∏ j ∈ S.erase i, F j (x j) (x (ρ j)) := by
    rw [← mul_prod_erase S _ hi]
    have hne : i ≠ ρ i := fun h => hj (h ▸ hi)
    have hval : shift h x (ρ i) = x (ρ i) + h := by
      change x (ρ i) + (if ρ i = ρ i then h else 0) = _
      simp
    rw [hw x h hne,hval]
    congr 1
    apply prod_congr rfl
    intro j hj'
    obtain ⟨hne',hj'⟩ := mem_erase.mp hj'
    rw [hw x h (show j ≠ ρ i from fun he => hj (he ▸ hj')),
      hw x h (ρ.injective.ne hne')]
  simp_rw [hz]
  rw [← sum_mul]
  have ht : (∑ h, F i (x i) (x (ρ i) + h)) = ∑ h, F i (x i) h :=
    Fintype.sum_equiv (Equiv.addLeft (x (ρ i))) _ _ fun _ => rfl
  rw [ht,hk]

theorem proper (hρ : Connected ρ) (hk : ∀ i a, ∑ b, F i a b = k i)
    (hs : S ≠ univ) :
    (Fintype.card A : ℤ)^S.card * count ρ S F =
      (Fintype.card A : ℤ)^(Fintype.card ι) * ∏ i ∈ S, k i := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|hn
    · subst S
      simp [count]
    obtain ⟨i,hi,hj⟩ := hρ S hn hs
    have hne : S.erase i ≠ univ := fun he => notMem_erase i S (he.symm ▸ mem_univ _)
    have hc : S.card = (S.erase i).card + 1 :=
      (card_erase_add_one hi).symm
    rw [hc,pow_succ,mul_assoc,drop_edge hk hi hj,← mul_prod_erase S _ hi,
      mul_left_comm _ (k i),ih (S.erase i) (erase_ssubset hi) hne,mul_left_comm (k i)]

/-- At zero shift, all differences are unchanged by a common translation
of the labels. The total on the full cycle is a multiple of the alphabet size. -/
theorem diagonal (ρ : Equiv.Perm ι) (i : ι) (f : ι → A → ℤ) :
    (Fintype.card A : ℤ) ∣ count ρ univ (fun j u v => f j (v-u)) := by
  let W := fun x : ι → A => ∏ j, f j (x (ρ j) - x j)
  let fiber := fun a : A => ∑ x : ι → A, if x i = a then W x else (0:ℤ)
  have h (a : A) : fiber 0 = fiber a := by
    apply Fintype.sum_equiv (Equiv.addRight (fun _ : ι => a))
    intro x
    change (if x i = 0 then W x else 0) =
      (if x i + a = a then W (x + fun _ => a) else 0)
    simp [W]
  refine ⟨fiber 0,?_⟩
  have ht : count ρ univ (fun j u v => f j (v-u)) = ∑ a : A, fiber a := by
    unfold fiber
    rw [sum_comm]
    simp [count,W]
  rw [ht, sum_congr rfl (fun a _ => (h a).symm)]
  simp

end LocalTransfer.Dyadic.Profile.Registers.Cycle
