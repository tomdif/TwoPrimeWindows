module
public import TwoPrimeWindows.FactorCatalogue
public import TwoPrimeWindows.FactorTail

/-!
# Isolation of the exceptional pairs

Every comparison has three possibilities. The entries represent the
same value, they are separated at least on a quadratic scale, or they
form one of the explicitly matched pairs from the two long families.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

namespace Price

variable {p q : Entry} {k i j m T : ℕ}

def ordinary (T : ℕ) := min (headGap T) (apart T)

lemma ordinary_pos (ht : 0 < T) : 0 < ordinary T :=
  lt_min (headGap_pos T) (by unfold apart; positivity)

def Matched (p q : Entry) : Prop :=
  8 ≤ q.1 ∧ q.2 = q.1 ∧ p = (2,2*q.1+1)

lemma Matched.diff (h : Matched p q) : value p - value q = near q.1 := by
  obtain ⟨ha,hb,hc⟩ := h
  rw [hc,doubled_eq,show value q = diagonal q.1 by
    change value (q.1,q.2) = diagonal q.1
    rw [hb,diagonal_eq (by omega)]]
  exact exact_near ha

def Compare (T : ℕ) (p q : Entry) : Prop :=
  (key p = key q ∧ value p = value q) ∨
    (key p ≠ key q ∧ (ordinary T ≤ |value p - value q| ∨ Matched p q ∨ Matched q p))

lemma Compare.flip (he : Compare T p q) : Compare T q p := by
  unfold Compare at *
  rw [abs_sub_comm]
  rcases he with ⟨hk,hv⟩|⟨hk,hv⟩
  · exact Or.inl ⟨hk.symm,hv.symm⟩
  exact Or.inr ⟨Ne.symm hk,hv.imp_right Or.symm⟩

lemma Compare.same (T : ℕ) (p : Entry) : Compare T p p := Or.inl ⟨rfl,rfl⟩

lemma Compare.far (hk : key p ≠ key q) (he : ordinary T ≤ value p - value q) :
    Compare T p q := Or.inr ⟨hk,Or.inl (he.trans (le_abs_self _))⟩

lemma reduced_initial (ha : Initial p) (hb : Initial q) (ht : p.2 ≤ T) (hu : q.2 ≤ T) :
    Compare T p q := by
  rcases initial_values ha hb ht hu with h|⟨hk,hv⟩
  · exact Or.inl h
  exact Or.inr ⟨hk,Or.inl ((min_le_left ..).trans hv)⟩

lemma outside_upper (hp : Admitted p) (ha : ¬Initial p) :
    8 ≤ p.2 ∧ value p ≤ 15/154 := by
  rcases split hp with h|⟨hl,ht⟩|⟨ht,hl⟩
  · contradiction
  · refine ⟨by omega,?_⟩
    change value (p.1,p.2) ≤ _
    rw [hl,doubled_eq]
    exact (doubled_mono (by decide : 5 ≤ 17) ht).trans (by norm_num [doubled])
  refine ⟨by omega,?_⟩
  change value (p.1,p.2) ≤ _
  rw [hl,diagonal_eq (by omega)]
  exact (diagonal_mono le_rfl ht).trans (by norm_num [diagonal])

lemma initial_outside (hp : Initial p) (hq : Admitted q) (ha : ¬Initial q)
    (ht : q.2 ≤ T) : Compare T p q := by
  obtain ⟨he,hu⟩ := outside_upper hq ha
  apply Compare.far
  · rw [key_outside ha]
    exact fun h => ha (h ▸ key_initial hp)
  have hc : headGap 8 = 2/1247 := by norm_num [headGap,headDen,headNum]
  apply (min_le_left ..).trans
  apply (headGap_mono (he.trans ht)).trans
  linarith only [hu,at_least hp,hc]

lemma key_doubled (hk : 17 ≤ k) : key (2,k) = (2,k) :=
  key_outside (by simp only [Initial]; omega)

lemma key_diagonal (hm : 8 ≤ m) : key (m,m) = (m,m) :=
  key_outside (by simp only [Initial]; omega)

lemma both_doubled (hi : 17 ≤ i) (hj : i < j) (ht : j ≤ T) :
    Compare T (2,i) (2,j) := by
  apply Compare.far
  · rw [key_doubled hi,key_doubled (by omega)]
    simp only [ne_eq,Prod.mk.injEq]
    omega
  · rw [doubled_eq,doubled_eq]
    apply (min_le_right ..).trans
    apply (apart_mono (by omega : 0 < i) (by omega : i ≤ T)).trans
    linarith only [doubled_step hi,doubled_mono (i:=i+1) (j:=j) (by omega) hj]

lemma both_diagonal (hi : 8 ≤ i) (hj : i < j) (ht : j ≤ T) :
    Compare T (i,i) (j,j) := by
  apply Compare.far
  · rw [key_diagonal hi,key_diagonal (by omega)]
    simp only [ne_eq,Prod.mk.injEq]
    omega
  · rw [diagonal_eq (by omega),diagonal_eq (by omega)]
    apply (min_le_right ..).trans
    apply (apart_mono (by omega : 0 < i+1) (by omega : i+1 ≤ T)).trans
    linarith only [diagonal_step hi,diagonal_mono (i:=i+1) (j:=j) (by omega) hj]

lemma distant_next (hm : 8 ≤ m) (ht : 2*m+2 ≤ T) :
    ordinary T ≤ diagonal m - doubled (2*m+2) := by
  rcases le_or_gt 10 m with h|h
  · exact (min_le_right ..).trans
      ((apart_mono (by omega : 0 < 2*m+2) ht).trans (next_twice h))
  apply (min_le_left ..).trans
  rw [headGap_late (by omega)]
  rcases (show m = 8 ∨ m = 9 by omega) with rfl|rfl <;> norm_num [diagonal,doubled]

lemma mixed (hk : 17 ≤ k) (hm : 8 ≤ m) (ht : k ≤ T) (hu : m ≤ T) :
    Compare T (2,k) (m,m) := by
  have hh : key (2,k) ≠ key (m,m) := by
    rw [key_doubled hk,key_diagonal hm]
    simp only [ne_eq,Prod.mk.injEq]
    omega
  rcases lt_trichotomy k (2*m+1) with h|h|h
  · apply Compare.far hh
    rw [doubled_eq,diagonal_eq (by omega)]
    apply (min_le_right ..).trans
    apply (apart_mono (by omega : 0 < m) hu).trans
    linarith only [twice hm,doubled_mono (i:=k) (j:=2*m) (by omega) (by omega)]
  · exact Or.inr ⟨hh,Or.inr (Or.inl ⟨hm,rfl,by rw [h]⟩)⟩
  apply Compare.flip
  apply Compare.far hh.symm
  rw [diagonal_eq (by omega),doubled_eq]
  have ht' := distant_next hm (T:=T) (by omega)
  linarith only [ht',doubled_mono (i:=2*m+2) (j:=k) (by omega) h]

theorem compare_entries (hp : Admitted p) (hq : Admitted q) (ht : p.2 ≤ T) (hu : q.2 ≤ T) :
    Compare T p q := by
  by_cases ha : Initial p
  · by_cases hb : Initial q
    · exact reduced_initial ha hb ht hu
    exact initial_outside ha hq hb hu
  by_cases hb : Initial q
  · exact (initial_outside hb hp ha ht).flip
  rcases p with ⟨a,i⟩
  rcases q with ⟨b,j⟩
  have hp' := (split hp).resolve_left ha
  have hq' := (split hq).resolve_left hb
  simp only at hp' hq' ht hu
  rcases hp' with ⟨rfl,hi⟩|⟨hi,he⟩ <;> rcases hq' with ⟨rfl,hj⟩|⟨hj,hf⟩
  · rcases lt_trichotomy i j with h|rfl|h
    · exact both_doubled hi h hu
    · exact Compare.same ..
    exact (both_doubled hj h ht).flip
  · subst j
    exact mixed hi hj ht hu
  · subst i
    exact (mixed hj hi hu ht).flip
  · subst i j
    rcases lt_trichotomy a b with h|rfl|h
    · exact both_diagonal hi h hu
    · exact Compare.same ..
    exact (both_diagonal hj h ht).flip

end Price

end Factor.Scalar

end
end TwoPrimeWindows.Returns
