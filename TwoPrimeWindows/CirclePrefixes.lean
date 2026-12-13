module
public import TwoPrimeWindows.CircleSharp
public import TwoPrimeWindows.ReturnPrefixes

/-!
# The sharp circle bound with all prefixes at once

Before any small set covers the circle, we show that one fewer
position than the final budget suffices to make the total remaining
distance strictly less than one third.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Circle

variable {x : ℕ → Fin 1 → ℝ} {b n k m j : ℕ} {P V : Finset ℕ}

lemma balance (hp : P ⊆ range n) (f : ℕ → ℝ)
    (he : ∀ j ∈ range (n+1) \ P, f j = t x j)
    (hd : ∀ j ∈ range n \ P, 2*t x j ≤ f (j+1)) :
    total x (range (n+1) \ P) + f 0 + ∑ j ∈ P, f (j+1) ≤
      (∑ j ∈ P, f j) + 2*t x n := by
  have hs : P ⊆ range (n+1) := hp.trans (range_mono (Nat.le_succ _))
  have h₁ := sum_le_sum hd
  rw [← mul_sum] at h₁
  have h₂ := sum_sdiff hp (f:=fun j => f (j+1))
  have h₃ := sum_sdiff hs (f:=f)
  rw [sum_congr (rfl : range (n+1) \ P = _) he] at h₃
  have h₄ := sum_sdiff hp (f:=t x)
  have h₅ := sum_sdiff hs (f:=t x)
  rw [sum_range_succ] at h₅
  rw [sum_range_succ'] at h₃
  unfold total
  linarith only [h₁,h₂,h₃,h₄,h₅]

lemma jump_sub (o : Orbit x b) : jumps o (n+1) ⊆ range n :=
  fun _ hj => mem_range.mpr (Nat.lt_of_succ_lt_succ (mem_filter.mp hj).2.1)

lemma jump_step (o : Orbit x b) (j : ℕ) (hj : j ∈ range n \ jumps o (n+1)) :
    2*t x j ≤ t x (j+1) := by
  obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
  exact doubles o (by_contra fun h => hn (mem_filter.mpr
    ⟨range_mono (Nat.le_succ _) hj,Nat.succ_lt_succ (mem_range.mp hj),h⟩))

/-- If all k possible jumps occur, no last position needs to
be added. The second use of the balance inequality clips large
distances, without changing any successor of a jump. -/
lemma full_jumps (o : Orbit x b) (hk : k = (b+1)/3) (hc : (jumps o (n+1)).card = k)
    (h : ∀ A ⊆ range (n+1), A.card ≤ k+1 → total x A ≤ 1/3)
    (h0 : 0 < t x 0) : total x (range (n+1) \ jumps o (n+1)) < 1/3 := by
  let P := jumps o (n+1)
  let U := range (n+1) \ P
  have hp : P ⊆ range n := jump_sub o
  have hs : P ⊆ range (n+1) := filter_subset ..
  have hu : n ∈ U := mem_sdiff.mpr ⟨mem_range.mpr (Nat.lt_succ_self _),
    fun he => lt_irrefl _ (mem_range.mp (hp he))⟩
  let u := 1/3 - total x P
  have hl (j : ℕ) (hj : j ∈ U) : t x j ≤ u := by
    obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
    have hh := h (insert j P) (insert_subset hj hs) ((card_insert_le ..).trans (by rw [show P.card = k from hc]))
    rw [total,sum_insert hn] at hh
    unfold u total
    linarith only [hh]
  let z := ∑ j ∈ P, t x (j+1)
  have hz : 0 ≤ z := sum_nonneg fun _ _ => nonneg ..
  have h₁ : total x U + t x 0 + z ≤ total x P + 2*t x n :=
    balance hp (t x) (fun _ _ => rfl) (jump_step o)
  change total x U < 1/3
  by_contra! hbig
  have hz' : z < u := by
    have := hl n hu
    unfold u at *
    linarith only [hbig,h0,h₁,this]
  have hpos := hz.trans_lt hz'
  let f := fun j => min (t x j) (2*u)
  have he (j : ℕ) (hj : j ∈ U) : f j = t x j :=
    min_eq_left (by linarith only [hl j hj,hpos])
  have hd (j : ℕ) (hj : j ∈ range n \ P) : 2*t x j ≤ f (j+1) := by
    have hj' : j ∈ U := sdiff_subset_sdiff (range_mono (Nat.le_succ n)) subset_rfl hj
    exact le_min (jump_step o j hj) (by linarith only [hl j hj'])
  have h₂ := balance hp f he hd
  have hz'' : ∑ j ∈ P, f (j+1) = z := by
    refine sum_congr rfl (fun j hj => min_eq_left ?_)
    have hm : t x (j+1) ≤ z := single_le_sum (f:=fun j => t x (j+1)) (fun _ _ => nonneg ..) hj
    linarith only [hm,hz',hpos]
  have hf : (∑ j ∈ P, f j) ≤ (k:ℝ)*(2*u) := by
    apply (sum_le_sum (g:=fun _ => 2*u) (fun j _ => min_le_right (t x j) _)).trans
    rw [sum_const,nsmul_eq_mul,show P.card = k from hc]
  have hf' : 0 < f 0 := lt_min h0 (by positivity)
  rw [hz''] at h₂
  have hb : (b:ℝ) ≤ 3*k+1 := by exact_mod_cast (show b ≤ 3*k+1 by omega)
  have hh : (k:ℝ) ≤ (3*k+1)*total x P + z := by
    have hm := sum_le_sum (s:=P) (fun j hj => carry_sum o (mem_filter.mp hj).2.2)
    rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,← mul_sum,show P.card = k from hc] at hm
    exact hm.trans (add_le_add (mul_le_mul_of_nonneg_right hb (total_nonneg x P)) le_rfl)
  have hk' : (1:ℝ) ≤ k := by
    have := (o.lo 0).trans (o.hi 0)
    exact_mod_cast (show 1 ≤ k by omega)
  have hv : u + total x P = 1/3 := sub_add_cancel ..
  linarith only [hbig,hf',h₂,hf,hl n hu,hh,hv,congrArg (fun y => (k:ℝ)*y) hv,
    mul_le_mul_of_nonneg_right hk' hpos.le]

def Light (x : ℕ → Fin 1 → ℝ) (n k : ℕ) :=
  ∀ A ⊆ range n, A.card ≤ k+1 → total x A ≤ 1/3

def Saves (x : ℕ → Fin 1 → ℝ) (n k : ℕ) :=
  ∃ P ⊆ range n, P.card ≤ k ∧ total x (range n \ P) < 1/3

lemma save_multiplier (o : Orbit x b) (hk : k = (b+1)/3) (h : Light x n k) :
    Saves x n k := by
  cases n with
  | zero => exact ⟨∅,empty_subset _,by simp,by norm_num [total]⟩
  | succ n =>
    by_cases hx : t x 0 = 0
    · exact ⟨∅,empty_subset _,by simp,by
        rw [total,sum_eq_zero (fun j _ => zero_start o hx j)]
        norm_num⟩
    have h0 := lt_of_le_of_ne (nonneg x 0) (Ne.symm hx)
    have hc : (jumps o (n+1)).card ≤ k := by subst k; exact jumps_card o h
    rcases eq_or_lt_of_le hc with he|he
    · exact ⟨_,filter_subset ..,hc,full_jumps o hk he h h0⟩
    let P := jumps o (n+1)
    have hp : P ⊆ range n := jump_sub o
    have hn : n ∈ range (n+1) \ P := mem_sdiff.mpr ⟨mem_range.mpr (Nat.lt_succ_self _),
      fun hj => lt_irrefl _ (mem_range.mp (hp hj))⟩
    have hs : insert n P ⊆ range (n+1) := insert_subset (mem_sdiff.mp hn).1 (filter_subset ..)
    have ht : (insert n P).card ≤ k := (card_insert_le ..).trans he
    refine ⟨_,hs,ht,?_⟩
    have hh := h _ hs (ht.trans (Nat.le_succ _))
    rw [total,sum_insert (mem_sdiff.mp hn).2] at hh
    have hu := balance hp (t x) (fun _ _ => rfl) (jump_step o (n:=n))
    have hz : 0 ≤ ∑ j ∈ P, t x (j+1) := sum_nonneg fun _ _ => nonneg ..
    rw [sdiff_insert,total]
    unfold total at hu
    linarith only [h0,hu,hz,hh,sum_erase_add _ (t x) hn]

lemma save_length (hn : n ≤ 2*k) (h : Light x n k) : Saves x n k := by
  by_cases hnk : n ≤ k
  · exact ⟨range n,subset_rfl,by rwa [card_range],by norm_num [total]⟩
  by_cases hx : ∃ j ∈ range n, 0 < t x j
  · obtain ⟨j,hj,hp⟩ := hx
    obtain ⟨U,hu,hc⟩ := exists_subset_card_eq
      (show k ≤ ((range n).erase j).card by rw [card_erase_of_mem hj,card_range]; omega)
    have hs := hu.trans (erase_subset ..)
    have hm : j ∉ U := fun he => notMem_erase _ _ (hu he)
    have ht := h (insert j U) (insert_subset hj hs)
      (by rw [card_insert_of_notMem hm,hc])
    rw [total,sum_insert hm] at ht
    refine ⟨range n \ U,sdiff_subset,?_,?_⟩
    · rw [card_sdiff_of_subset hs,hc,card_range]
      omega
    rw [Finset.sdiff_sdiff_eq_self hs,total]
    linarith only [ht,hp]
  push Not at hx
  refine ⟨∅,empty_subset _,by simp,?_⟩
  rw [sdiff_empty]
  exact (sum_nonpos hx).trans_lt (by norm_num)

lemma total_mono (h : P ⊆ V) : total x P ≤ total x V :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => nonneg ..)

def AllPrefixes (x : ℕ → Fin 1 → ℝ) (n : ℕ) (P : Finset ℕ) :=
  ∀ v ≤ n, Completes x 3 (range v) (range v ∩ P)

lemma save_good (h : total x (range n \ P) < 1/3) : AllPrefixes x n P := by
  intro v hv
  refine small ((total_mono ?_).trans_lt h)
  intro j hj
  obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
  exact mem_sdiff.mpr ⟨range_mono hv hj,fun he => hn (mem_inter.mpr ⟨hj,he⟩)⟩

/-- Use the heaviest k old positions and the new position. The old
ones leave a small exterior at every shorter length. -/
lemma transition (hs : Saves x j k) (hh : ¬ Light x (j+1) k) (ho : Light x j k) :
    ∃ P ⊆ range (j+1), P.card ≤ k+1 ∧ total x (range j \ P) < 1/3 ∧
      1/3 < total x P := by
  classical
  let T := (range j).powerset.filter fun U => U.card ≤ k
  have ht : T.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp⟩⟩
  obtain ⟨M,hm,hmax⟩ := T.exists_max_image (total x) ht
  obtain ⟨hm,hk⟩ := mem_filter.mp hm
  have hM := mem_powerset.mp hm
  have hs' : insert j M ⊆ range (j+1) :=
    insert_subset (mem_range.mpr (Nat.lt_succ_self _)) (hM.trans (range_mono (Nat.le_succ _)))
  refine ⟨_,hs',(card_insert_le ..).trans (Nat.add_le_add_right hk _),?_,?_⟩
  · obtain ⟨A,ha,hc,hw⟩ := hs
    have h₁ : total x A ≤ total x M := hmax _ (mem_filter.mpr ⟨mem_powerset.mpr ha,hc⟩)
    have h₂ : total x (range j \ A) + total x A = total x (range j) := sum_sdiff ha
    have h₃ : total x (range j \ M) + total x M = total x (range j) := sum_sdiff hM
    apply lt_of_le_of_lt (total_mono (sdiff_subset_sdiff subset_rfl (subset_insert ..)))
    linarith only [h₁,h₂,h₃,hw]
  unfold Light at hh
  push Not at hh
  obtain ⟨A,ha,hc,hw⟩ := hh
  have hsub : A.erase j ⊆ range j := by
    intro i hi
    obtain ⟨hne,hi⟩ := mem_erase.mp hi
    have := mem_range.mp (ha hi)
    exact mem_range.mpr (by omega)
  have hj : j ∈ A := by
    by_contra hn
    rw [erase_eq_of_notMem hn] at hsub
    exact hw.not_ge (ho _ hsub hc)
  have hu : total x (A.erase j) ≤ total x M :=
    hmax _ (mem_filter.mpr ⟨mem_powerset.mpr hsub,by rw [card_erase_of_mem hj]; omega⟩)
  have he : total x (A.erase j) + t x j = total x A := sum_erase_add _ _ hj
  have hm' : j ∉ M := fun h => lt_irrefl _ (mem_range.mp (hM h))
  have he' : total x (insert j M) = t x j + total x M := sum_insert hm'
  linarith only [hu,he,he',hw]

theorem prefix_core (hn : 0 < n)
    (hsave : ∀ i < n, Light x i k → Saves x i k) :
    ∃ P ⊆ range n, P.card ≤ k+1 ∧ AllPrefixes x n P := by
  classical
  by_cases h : Light x n k
  · have hl : Light x (n-1) k :=
      fun A ha hs => h A (ha.trans (range_mono (by omega))) hs
    obtain ⟨Q,hq,ht,hs⟩ := hsave _ (by omega) hl
    have hsub : insert (n-1) Q ⊆ range n := insert_subset (mem_range.mpr (by omega))
      (hq.trans (range_mono (Nat.sub_le ..)))
    refine ⟨_,hsub,(card_insert_le ..).trans (by omega),save_good ((total_mono ?_).trans_lt hs)⟩
    intro i hi
    obtain ⟨hi,he'⟩ := mem_sdiff.mp hi
    have := mem_range.mp hi
    simp only [mem_insert] at he'
    exact mem_sdiff.mpr ⟨mem_range.mpr (by omega),fun h' => he' (.inr h')⟩
  have h0 : ∃ i, ¬ Light x i k := ⟨n,h⟩
  have hn' := Nat.find_min' h0 h
  have hn'' := Nat.find_spec h0
  have hj (i : ℕ) (hi : i < Nat.find h0) : Light x i k := not_not.mp (Nat.find_min h0 hi)
  generalize Nat.find h0 = i at hn' hn'' hj
  cases i with
  | zero =>
    apply False.elim (hn'' ?_)
    intro A ha _
    have := subset_empty.mp (show A ⊆ ∅ by simpa using ha)
    norm_num [this,total]
  | succ i =>
    have hl := hj i (Nat.lt_succ_self _)
    have hs := hsave i hn' hl
    obtain ⟨P,hp,hc,hu,hh⟩ := transition hs hn'' hl
    refine ⟨P,hp.trans (range_mono hn'),hc,fun v hv => ?_⟩
    rcases le_or_gt v i with he|he
    · exact save_good hu v he
    exact large (hh.trans_le (total_mono (subset_inter (hp.trans (range_mono he)) subset_rfl)))

/-- For an arbitrary list, a common choice through length n can
use at most the indicated half-length budget. -/
theorem prefix_length (x : ℕ → Fin 1 → ℝ) (n : ℕ) :
    ∃ P ⊆ range n, P.card ≤ n/2+1 ∧ AllPrefixes x n P := by
  rcases n.eq_zero_or_pos with rfl|hn
  · exact ⟨∅,empty_subset _,by simp,save_good (by norm_num [total])⟩
  exact prefix_core hn (fun i hi => save_length (by omega))

/-- A common choice through length n needs exactly the same uniform
budget as a choice just for length n. -/
theorem prefix_upper (o : Orbit x b) (n : ℕ) :
    ∃ P ⊆ range n, P.card ≤ worst b n ∧ AllPrefixes x n P := by
  rcases n.eq_zero_or_pos with rfl|hn
  · exact ⟨∅,empty_subset _,by simp,save_good (by norm_num [total])⟩
  rw [worst,ite_eq_right hn.ne']
  rcases le_total (n/2) ((b+1)/3) with h|h
  · rw [min_eq_left h]
    exact prefix_length x n
  rw [min_eq_right h]
  exact prefix_core hn (fun _ _ => save_multiplier o rfl)

theorem prefix_sharp (hb : 2 ≤ b) (n m : ℕ) :
    (∀ {x : ℕ → Fin 1 → ℝ}, Orbit x b → ∃ P ⊆ range n,
      P.card ≤ m ∧ AllPrefixes x n P) ↔ worst b n ≤ m := by
  constructor
  · intro h
    apply (sharp hb n m).mp
    intro x o
    obtain ⟨P,hp,ht,hc⟩ := h o
    have hh := hc n le_rfl
    rw [inter_eq_right.mpr hp] at hh
    exact ⟨P,hp,ht,hh⟩
  intro hm x o
  obtain ⟨P,hp,ht,hc⟩ := prefix_upper o n
  exact ⟨P,hp,ht.trans hm,hc⟩

/-- Exact cost for a single fixed set on the infinite orbit,
with no digit beyond the end of a word available for correction. -/
theorem infinite_sharp (hb : 2 ≤ b) (m : ℕ) :
    (∀ {x : ℕ → Fin 1 → ℝ}, Orbit x b → ∃ P : Finset ℕ,
      P.card ≤ m ∧ ∀ n, Completes x 3 (range n) (range n ∩ P)) ↔
    (b+1)/3+1 ≤ m := by
  constructor
  · intro h
    let n := 2*((b+1)/3)
    have hw : worst b n = (b+1)/3+1 := by unfold worst n; split <;> omega
    rw [← hw]
    apply (sharp hb n m).mp
    intro x o
    obtain ⟨P,hp,hc⟩ := h o
    exact ⟨_,inter_subset_left,(card_le_card inter_subset_right).trans hp,hc n⟩
  intro hm x o
  choose S _ ht hh using prefix_upper o
  have hk (n : ℕ) : (S n).card ≤ m := (ht n).trans (by unfold worst; split <;> omega)
  obtain ⟨P,hp,hres⟩ := frequent_restrictions hk
  refine ⟨P,hp,fun n => ?_⟩
  obtain ⟨v,hv,he⟩ := hres n
  rw [← he]
  exact hh v n hv

end Circle

end
end TwoPrimeWindows.Returns
