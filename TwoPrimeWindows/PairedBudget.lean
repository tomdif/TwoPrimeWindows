module
public import TwoPrimeWindows.PairedLift

/-!
# Counting a list without a divisibility hypothesis at its left end

A radix chain and a bounded number of additional tests suffice. The
left end may fail to divide the right end. Pairing two such lists
will restore the divisibility needed for composition.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Paired

open _root_.LocalTransfer.Dyadic.Profile.Tree Finset

variable {s d c m V W u F P T Y n : ℕ} {U A : Finset ℕ}

lemma on_interval (h : usable F P T U) (ha : n ∈ readings T U) :
    P < n ∧ n ∣ T ∧ F ∣ n := by
  obtain ⟨v,hv,he⟩ := h.entry ha
  obtain ⟨r,_,he',hr,hf⟩ := h.realize hv
  rw [he] at he'
  have hh := Nat.eq_of_mul_eq_mul_left (h v hv).1 he'
  exact ⟨hh.symm ▸ hr,by rw [he]; exact dvd_mul_left _ _,hh.symm ▸ hf⟩

lemma count_chain (hs : 0 < s) (h : usable F P T (chain s (d+1))) :
    Budget s P T 1 (readings T (chain s (d+1))) := by
  let A := readings T (chain s (d+1))
  have ht : P < T := (on_interval h (final_test (chain_one s (Nat.succ_pos _)) _)).1
  intro X hx
  rw [pow_one]
  have he : Spaced s (A.filter fun q => q ≤ X) := fun p hp q hq =>
    spaced_chain hs h p (mem_filter.mp hp).1 q (mem_filter.mp hq).1
  apply he.count ((le_min ht.le hx).trans (Nat.le_mul_of_pos_left _ hs))
  intro q hq
  obtain ⟨hq,hle⟩ := mem_filter.mp hq
  obtain ⟨hp,hd,_⟩ := on_interval h hq
  exact ⟨hp,Nat.mul_le_mul_left _ (le_min (Nat.le_of_dvd (Nat.zero_lt_of_lt ht) hd) hle)⟩

lemma count_more (hs : 0 < s) (h : usable F P T (chain s (d+1) ∪ U)) (hc : U.card ≤ c) :
    Budget s P T (1+c) (readings T (chain s (d+1) ∪ U)) := by
  have h' : usable F P T (chain s (d+1)) := fun v hv => h v (mem_union_left _ hv)
  rw [show readings T (chain s (d+1) ∪ U) =
    readings T (chain s (d+1)) ∪ readings T U by unfold readings; rw [image_union]]
  exact (count_chain hs h').extra hs (card_image_le.trans hc)

lemma count_main (hs : 0 < s) (h : usable F P T (mainList s c d V)) :
    Budget s P T (1+(c+2)) (readings T (mainList s c d V)) := by
  refine count_more hs h ((card_union_le _ _).trans ?_)
  rw [card_singleton]
  unfold chain
  exact Nat.succ_le_succ (card_image_le.trans (card_range _).le)

lemma count_front (hs : 0 < s) (hd : 0 < d) (h : usable F P Y (front s d)) :
    Budget s P Y 2 (readings Y (front s d)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  exact count_more hs h (card_singleton _).le

variable {B : ℕ}
namespace Setup
variable (p : Setup s c d m V W u)
include p

theorem trace_main (hp : 0 < P) (he : T=W*P) (h : usable F P T (mainList s c d V)) :
    Traced s F P T (1+(c+2)) (d+1) 1 (readings T (mainList s c d V)) := by
  have hd : P ∣ T := by rw [he]; exact dvd_mul_left _ _
  refine ⟨⟨h.segment hp hd (main_one ..),count_main p.pos h⟩,
    h.route p.base (fun i hi => mem_union_left _ (chain_mem (Nat.lt_succ_of_le hi))) ?_⟩
  rw [he]
  apply Nat.mul_le_mul_right
  have hs := p.base
  exact p.w_bounds.2.trans (by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega))

lemma trace_front (hd : Y=(s^d*u)*B) (he : P=W*B) (h : usable F P Y (front s d)) :
    Route s P Y d 1 (readings Y (front s d)) := by
  have hh := p.digits
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  have hu := p.u_bounds
  have hw : 2 ≤ W := by have := p.w_large; have := p.base; omega
  have hle : s*u ≤ (s-1)*W := by
    have hs := p.base
    have h₁ := Nat.mul_le_mul_right W (show 2 ≤ s-1 by omega)
    rw [show s*u = W+1+u by rw [p.link,← Nat.succ_mul]; congr 1; omega]
    omega
  rw [hj] at h ⊢
  apply h.route p.base (fun i hi => mem_union_left _ (chain_mem (Nat.lt_succ_of_le hi)))
  rw [hd,he,hj,pow_succ]
  calc
    _ = s^j*(s*u)*B := by ring
    _ ≤ s^j*((s-1)*W)*B := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle)
    _ = _ := by ring

theorem trace_pair (hp : 0 < P) (ht : P ∣ T) (hy : T=W*Y)
    (hd : Y=(s^d*u)*B) (he : P=W*B)
    (h : usable F P Y (front s d)) (hl : usable F Y T (mainList s c d V)) :
    Traced s F P T (2+(1+(c+2))) (d+(d+1)) 2
      (readings Y (front s d) ∪ readings T (mainList s c d V)) := by
  have h₀ : 1 ∈ front s d := mem_union_left _ (chain_one s p.digits)
  have hf := p.trace_main (hp.trans (on_interval h (final_test h₀ _)).1) hy hl
  refine ⟨⟨⟨hp,ht,mem_union_right _ hf.last,?_⟩,
    (count_front p.pos p.digits h).append hf.price p.pos hf.toSegment⟩,
    (p.trace_front hd he h).append hf.route⟩
  intro q hq
  rcases mem_union.mp hq with hq|hq
  · obtain ⟨hp',hy',hr⟩ := on_interval h hq
    exact ⟨hp',dvd_trans hy' hf.span,hr⟩
  · obtain ⟨hy',ht',hr⟩ := hf.holds q hq
    exact ⟨(on_interval h (final_test h₀ _)).1.trans hy',ht',hr⟩

end Setup

end LocalTransfer.Dyadic.Profile.Paired
