module
public import TwoPrimeWindows.FactorIsolation

/-!
# Exact separation of unequal coefficients

Up to a cap of 48 the smallest positive difference comes from the
initial list. Starting at 49 a matched pair is closest. This gives a
sharp threshold for identifying a coefficient from an interval of
possible values.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

namespace Price

variable {p q : Entry} {T k m : ℕ}

def lastIndex (T : ℕ) := (T-1)/2

def spacing (T : ℕ) := if T ≤ 48 then headGap T else near (lastIndex T)

lemma last_bounds (ht : 49 ≤ T) :
    24 ≤ lastIndex T ∧ 2*lastIndex T+1 ≤ T ∧ T ≤ 2*lastIndex T+2 := by
  unfold lastIndex
  omega

lemma positive (T : ℕ) : 0 < spacing T := by
  unfold spacing
  split
  · exact headGap_pos T
  next ht => exact near_pos (lt_of_lt_of_le (by decide) (last_bounds (by omega)).1)

lemma cap_bound (ht : 49 ≤ T) : near (lastIndex T) ≤ apart T := by
  obtain ⟨hm,_,hu⟩ := last_bounds ht
  have he : (24:ℝ) ≤ lastIndex T := by exact_mod_cast hm
  apply (near_bounds (show 8 ≤ lastIndex T by omega)).2.trans
  apply le_trans _ (apart_mono (by omega) hu)
  unfold apart
  obtain ⟨x,hx,hh⟩ := exists_nonneg_add_of_le he
  push_cast
  rw [← hh]
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

lemma before_cap (ht : 3 ≤ T) (hu : T ≤ 48) : headGap T ≤ apart T := by
  rcases le_or_gt T 3 with h|h
  · rw [show T = 3 by omega]
    norm_num [headGap,headNum,headDen,apart]
  rcases le_or_gt T 11 with h|h
  · apply (headGap_mono (by omega : 4 ≤ T)).trans
    apply le_trans _ (apart_mono (by omega) h)
    norm_num [headGap,headNum,headDen,apart]
  rcases le_or_gt T 15 with h|h
  · apply (headGap_mono (by omega : 12 ≤ T)).trans
    apply le_trans _ (apart_mono (by omega) h)
    norm_num [headGap,headNum,headDen,apart]
  rw [headGap_late (by omega)]
  apply le_trans _ (apart_mono (by omega) hu)
  norm_num [apart]

lemma spacing_le (ht : 3 ≤ T) : spacing T ≤ ordinary T := by
  unfold spacing ordinary
  split
  next hu => exact le_min le_rfl (before_cap ht hu)
  next hu =>
    have hb : 49 ≤ T := by omega
    refine le_min ?_ (cap_bound hb)
    rw [headGap_late (by omega)]
    exact (near_mono (by decide) (last_bounds hb).1).trans (by norm_num [near])

lemma matched_spacing (hm : 8 ≤ m) (ht : 2*m+1 ≤ T) : spacing T ≤ near m := by
  unfold spacing
  split
  next he =>
    rw [headGap_late (by omega)]
    exact le_trans (by norm_num [near]) (near_mono (by omega) (show m ≤ 23 by omega))
  exact near_mono (by omega) (by unfold lastIndex; omega)

lemma Matched.lower (h : Matched p q) (ht : p.2 ≤ T) :
    spacing T ≤ |value p - value q| := by
  rw [h.diff]
  have he : 2*q.1+1 ≤ T := by rw [h.2.2] at ht; exact ht
  exact (matched_spacing h.1 he).trans (le_abs_self _)

theorem distinct (hp : Admitted p) (hq : Admitted q) (ht : p.2 ≤ T) (hu : q.2 ≤ T) :
    (key p = key q ∧ value p = value q) ∨
      (key p ≠ key q ∧ spacing T ≤ |value p-value q|) := by
  rcases compare_entries hp hq ht hu with h|⟨ha,he⟩
  · exact Or.inl h
  refine Or.inr ⟨ha,?_⟩
  rcases he with he|he|he
  · exact (spacing_le ((bounds hp).2.2.trans ht)).trans he
  · exact he.lower ht
  rw [abs_sub_comm]
  exact he.lower hu

theorem value_eq_iff (hp : Admitted p) (hq : Admitted q) :
    value p = value q ↔ key p = key q := by
  rcases distinct hp hq (le_max_left p.2 q.2) (le_max_right ..) with ⟨hk,hv⟩|⟨hk,hv⟩
  · exact iff_of_true hv hk
  refine iff_of_false ?_ hk
  intro he
  rw [he,sub_self,abs_zero] at hv
  exact (positive _).not_ge hv

def Witness (T : ℕ) (p q : Entry) :=
  Admitted p ∧ Admitted q ∧ p.2 ≤ T ∧ q.2 ≤ T ∧ value p - value q = spacing T

theorem closest (ht : 3 ≤ T) : ∃ p q, Witness T p q := by
  by_cases he : 48 < T
  · let m := lastIndex T
    obtain ⟨hm,hk,_⟩ := last_bounds he
    change 24 ≤ m at hm
    change 2*m+1 ≤ T at hk
    refine ⟨(2,2*m+1),(m,m),Or.inl ⟨rfl,by change 3 ≤ 2*m+1; omega⟩,
      Or.inr (Or.inr (Or.inr ⟨by change 5 ≤ m; omega,rfl⟩)),hk,?_,?_⟩
    · change m ≤ T; omega
    rw [doubled_eq,diagonal_eq (by omega),spacing,ite_eq_right he.not_ge]
    exact exact_near (by omega)
  have hu : spacing T = headGap T := ite_eq_left (by omega)
  rcases le_or_gt T 3 with h|h
  · refine ⟨(2,3),(3,3),by unfold Admitted; decide,by unfold Admitted; decide,
      by change 3 ≤ T; omega,by change 3 ≤ T; omega,?_⟩
    rw [hu,show T = 3 by omega]
    norm_num [value,rate,ratio,headGap,headNum,headDen]
  rcases le_or_gt T 4 with h|h
  · refine ⟨(2,3),(3,4),by unfold Admitted; decide,by unfold Admitted; decide,
      by change 3 ≤ T; omega,by change 4 ≤ T; omega,?_⟩
    rw [hu,show T = 4 by omega]
    norm_num [value,rate,ratio,headGap,headNum,headDen]
  rcases le_or_gt T 5 with h|h
  · refine ⟨(4,5),(4,4),by unfold Admitted; decide,by unfold Admitted; decide,
      by change 5 ≤ T; omega,by change 4 ≤ T; omega,?_⟩
    rw [hu,show T = 5 by omega]
    norm_num [value,rate,ratio,headGap,headNum,headDen]
  rcases le_or_gt T 11 with h|h
  · refine ⟨(3,4),(3,6),by unfold Admitted; decide,by unfold Admitted; decide,
      by change 4 ≤ T; omega,by change 6 ≤ T; omega,?_⟩
    have hh : headGap T = 2/1247 := by
      unfold headGap headNum headDen
      split_ifs <;> first | omega | norm_num
    rw [hu,hh]
    norm_num [value,rate,ratio]
  rcases le_or_gt T 12 with h|h
  · refine ⟨(4,5),(2,12),by unfold Admitted; decide,by unfold Admitted; decide,
      by change 5 ≤ T; omega,by change 12 ≤ T; omega,?_⟩
    rw [hu,show T = 12 by omega]
    norm_num [value,rate,ratio,headGap,headNum,headDen]
  rcases le_or_gt T 15 with h|h
  · refine ⟨(5,5),(2,13),by unfold Admitted; decide,by unfold Admitted; decide,
      by change 5 ≤ T; omega,by change 13 ≤ T; omega,?_⟩
    have hh : headGap T = 1/2300 := by
      unfold headGap headNum headDen
      split_ifs <;> first | omega | norm_num
    rw [hu,hh]
    norm_num [value,rate,ratio]
  refine ⟨(2,16),(7,7),by unfold Admitted; decide,by unfold Admitted; decide,
    by change 16 ≤ T; omega,by change 7 ≤ T; omega,?_⟩
  rw [hu,headGap_late (by omega)]
  norm_num [value,rate,ratio]

end Price

end Factor.Scalar

end
end TwoPrimeWindows.Returns
