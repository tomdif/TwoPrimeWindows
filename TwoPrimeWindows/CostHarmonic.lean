module
public import TwoPrimeWindows.CostPowerGap
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Harmonic mass of a finite list

Bounds by cardinality and dyadic size, using only rational sums.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Cost

open Finset
open scoped Classical


variable {n B j c M Y : ℕ} {T : Finset ℕ}

def harmonic (n : ℕ) : ℚ := loss 1 (Ioc 0 n)

lemma loss_scale (c : ℕ) (T : Finset ℕ) :
    loss c T = (c:ℚ)*loss 1 T := by
  unfold loss
  rw [mul_sum]
  apply sum_congr rfl
  intro q hq
  simp [div_eq_mul_inv]

lemma harmonic_mono : Monotone harmonic := by
  intro m n h
  exact loss_mono (Ioc_subset_Ioc_right h)

lemma harmonic_bound (ht : ∀ q ∈ T, 0 < q) :
    loss 1 T ≤ harmonic T.card := by
  induction T using Finset.induction_on_max with
  | empty => simp [loss,harmonic]
  | @insert q T h ih =>
    have hp := ht q (mem_insert_self ..)
    have ht' (i : ℕ) (hi : i ∈ T) : 0 < i := ht i (mem_insert_of_mem hi)
    have hs : insert q T ⊆ Ioc 0 q := by
      intro i hi
      refine mem_Ioc.mpr ⟨ht i hi,?_⟩
      rcases mem_insert.mp hi with rfl|he
      · exact le_rfl
      exact (h i he).le
    have hn : q ∉ T := fun e => (h q e).false
    have he := card_le_card hs
    rw [card_insert_of_notMem hn,Nat.card_Ioc,Nat.sub_zero] at he
    rw [card_insert_of_notMem hn]
    have hr : Ioc 0 (T.card+1) = insert (T.card+1) (Ioc 0 T.card) := by
      ext i
      simp only [mem_Ioc,mem_insert]
      omega
    unfold harmonic
    rw [hr]
    unfold loss
    rw [sum_insert hn,sum_insert (by simp)]
    exact add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by exact_mod_cast he)) (ih ht')

lemma harmonic_double (hn : 0 < n) :
    1/2 ≤ harmonic (2*n) - harmonic n ∧ harmonic (2*n) - harmonic n ≤ 1 := by
  have hd : Disjoint (Ioc 0 n) (Ioc n (2*n)) := by
    refine disjoint_left.mpr fun i hi hi' => ?_
    exact (mem_Ioc.mp hi').1.not_ge (mem_Ioc.mp hi).2
  have he : harmonic (2*n) - harmonic n = loss 1 (Ioc n (2*n)) := by
    unfold harmonic loss
    rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le n) (by omega : n ≤ 2*n),sum_union hd,
      add_sub_cancel_left]
  rw [he]
  have hh : (0:ℚ) < n := by exact_mod_cast hn
  have hc : (Ioc n (2*n)).card = n := by rw [Nat.card_Ioc]; omega
  constructor
  · calc
      _ = ∑ _q ∈ Ioc n (2*n), (1:ℚ)/(2*n:ℕ) := by
        rw [sum_const,hc,nsmul_eq_mul]
        push_cast
        field_simp
      _ ≤ _ := by
        apply sum_le_sum
        intro q hq
        have h := mem_Ioc.mp hq
        have hq' := hn.trans h.1
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by exact_mod_cast h.2)
  · calc
      _ ≤ ∑ _q ∈ Ioc n (2*n), (1:ℚ)/n := by
        apply sum_le_sum
        intro q hq
        exact div_le_div_of_nonneg_left (by positivity) hh
          (by exact_mod_cast (mem_Ioc.mp hq).1.le)
      _ = _ := by rw [sum_const,hc,nsmul_eq_mul]; field_simp

theorem harmonic_pow (j : ℕ) :
    (j:ℚ)/2+1 ≤ harmonic (2^j) ∧ harmonic (2^j) ≤ (j:ℚ)+1 := by
  induction j with
  | zero =>
    have he : Ioc 0 1 = ({1} : Finset ℕ) := by
      ext i
      simp only [mem_Ioc,mem_singleton]
      omega
    simp [harmonic,loss,he]
  | succ j ih =>
    have hh := harmonic_double (show 0 < 2^j by positivity)
    rw [pow_succ',Nat.cast_succ]
    constructor <;> linarith

end LocalTransfer.Dyadic.Profile.Cost
