module
import Mathlib.Tactic.IntervalCases
public import TwoPrimeWindows.FactorModes

/-!
# Exact separation in the finite part of the coefficient set

A table of 26 pairs covers the initial cases. All comparisons here
use integer arithmetic and ordinary kernel reduction. The unbounded
families are handled by inequalities in separate lemmas.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

namespace Price

variable {p q : Entry} {t T : ℕ}

def headNum (t : ℕ) : ℕ :=
  if t ≤ 3 then 2 else if t ≤ 5 then 1 else if t ≤ 11 then 2
  else if t = 12 then 4 else 1

def headDen (t : ℕ) : ℕ :=
  if t ≤ 3 then 63 else if t = 4 then 301 else if t = 5 then 376
  else if t ≤ 11 then 1247 else if t = 12 then 3713
  else if t ≤ 15 then 2300 else 6713

def headGap (t : ℕ) : ℝ := headNum t / (headDen t:ℝ)

def num (p : Entry) := p.1*(p.2-2)
def den (p : Entry) := (p.1-1)*p.2*(p.2+1) + p.1

def catalogue : List Entry :=
  [(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),
   (2,10),(2,11),(2,12),(2,13),(2,14),(2,15),(2,16),
   (3,3),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),
   (4,4),(4,5),(5,5),(6,6),(7,7)]

def checkPair (p q : Entry) : Bool :=
  let d := den p * den q
  let u := num p * den q
  let v := num q * den p
  let k := max p.2 q.2
  if key p = key q then decide (u = v)
  else decide (d*headNum k + u*headDen k ≤ v*headDen k ∨
    d*headNum k + v*headDen k ≤ u*headDen k)

theorem table_ok : (catalogue.all (fun p => catalogue.all (checkPair p))) = true := by
  decide

theorem table_lower : (catalogue.all fun p => decide (5 * den p ≤ 49 * num p)) = true := by
  decide

lemma listed (hp : Initial p) : p ∈ catalogue := by
  rcases p with ⟨l,h⟩
  simp only [Initial] at hp
  rcases hp with ⟨rfl,hl,hh⟩|⟨rfl,hl,hh⟩|⟨rfl,hl,hh⟩|⟨hl,hh,rfl⟩
  · interval_cases h <;> decide
  · interval_cases h <;> decide
  · interval_cases h <;> decide
  interval_cases h <;> decide

lemma headDen_pos (t : ℕ) : (0:ℝ) < headDen t := by
  unfold headDen
  split_ifs <;> norm_num

lemma headGap_pos (t : ℕ) : 0 < headGap t := by
  apply div_pos _ (headDen_pos t)
  unfold headNum
  split_ifs <;> norm_num

lemma headGap_late (ht : 16 ≤ t) : headGap t = 1/6713 := by
  unfold headGap headNum headDen
  split_ifs <;> first | omega | norm_num

lemma headGap_mono : Antitone headGap := by
  apply antitone_nat_of_succ_le
  intro t
  rcases le_or_gt 16 t with h|h
  · rw [headGap_late h,headGap_late (t:=t+1) (by omega)]
  interval_cases t <;> norm_num [headGap,headNum,headDen]

lemma den_pos (hp : Admitted p) : (0:ℝ) < den p := by
  apply Nat.cast_pos.mpr
  have := (bounds hp).1
  unfold den
  omega

lemma value_num (hp : Admitted p) : value p = num p / (den p:ℝ) := by
  obtain ⟨hl,_,ht⟩ := bounds hp
  have hh : (1:ℝ) < p.1 := by exact_mod_cast hl
  have he := rate_den hl p.2
  have hs := den_pos hp
  rw [value,rate,add_sub_cancel_left,div_eq_div_iff he.ne' hs.ne']
  simp only [num,den,Nat.cast_add,Nat.cast_one,Nat.cast_mul,
    Nat.cast_sub (show 1 ≤ p.1 by omega),Nat.cast_sub (show 2 ≤ p.2 by omega),Nat.cast_ofNat]
  unfold ratio
  have := sub_pos.mpr hh
  field_simp

lemma at_least (hp : Initial p) : 5/49 ≤ value p := by
  have hh := of_decide_eq_true (List.all_eq_true.mp table_lower p (listed hp))
  rw [value_num hp.admit,div_le_div_iff₀ (by norm_num) (den_pos hp.admit),mul_comm (num p:ℝ)]
  exact_mod_cast hh

lemma cleared {k : ℕ} (hp : Admitted p) (hq : Admitted q)
    (he : den p * den q * headNum k + num p * den q * headDen k ≤
      num q * den p * headDen k) : headGap k ≤ value q - value p := by
  have hf : (den p:ℝ)*den q*headNum k + (num p:ℝ)*den q*headDen k ≤
      (num q:ℝ)*den p*headDen k := by exact_mod_cast he
  rw [value_num hp,value_num hq,headGap]
  have := headDen_pos k
  have := den_pos hp
  have := den_pos hq
  field_simp
  linarith only [hf]

lemma initial_values (hp : Initial p) (hq : Initial q) (ht : p.2 ≤ T) (ht' : q.2 ≤ T) :
    (key p = key q ∧ value p = value q) ∨
      (key p ≠ key q ∧ headGap T ≤ |value p - value q|) := by
  have he := List.all_eq_true.mp (List.all_eq_true.mp table_ok p (listed hp)) q (listed hq)
  simp only [checkPair] at he
  split at he
  next hk =>
    refine Or.inl ⟨hk,?_⟩
    rw [value_num hp.admit,value_num hq.admit,
      div_eq_div_iff (den_pos hp.admit).ne' (den_pos hq.admit).ne']
    exact_mod_cast of_decide_eq_true he
  next hk =>
    refine Or.inr ⟨hk,(headGap_mono (max_le ht ht')).trans ?_⟩
    rcases of_decide_eq_true he with ha|ha
    · rw [abs_sub_comm]
      exact (cleared hp.admit hq.admit ha).trans (le_abs_self _)
    rw [Nat.mul_comm (den p) (den q)] at ha
    exact (cleared hq.admit hp.admit ha).trans (le_abs_self _)

end Price

end Factor.Scalar

end
end TwoPrimeWindows.Returns
