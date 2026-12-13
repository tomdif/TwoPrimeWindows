module
public import TwoPrimeWindows.TreeWalk

/-!
# Counting the ordinary tests

The first jump of each main list has ratio at most s-1. Every later
jump has ratio s. Extra tests cannot reduce the count.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Tree

open Finset
variable {s P T d b j l v n F : ℕ} {U : Finset ℕ}

lemma ratio_short (hs : 3 ≤ s) (d : ℕ) :
    ratio s (d+1) ≤ s^d*(s-1) := by
  have h := ratio_sum hs (d+1)
  rw [Radix.sum,pow_succ] at h
  rw [Nat.mul_sub,Nat.mul_one]
  omega

lemma usable.route (hs : 3 ≤ s) (h : usable F P T U)
    (hu : ∀ i ≤ d, s^i ∈ U) (hi : T ≤ s^d*(s-1)*P) :
    Route s P T (d+1) 1 (readings T U) := by
  have hs' : 0 < s := by omega
  obtain ⟨q,hq,he,hp,_⟩ := h.realize (hu d le_rfl)
  have hlow : q ≤ (s-1)*P := by
    rw [he,Nat.mul_assoc] at hi
    exact Nat.le_of_mul_le_mul_left hi (Nat.pow_pos hs')
  have all (i : ℕ) (hl : i ≤ d) :
      Walk s P (readings T U) (s^i*q) (i+1) 1 := by
    induction i with
    | zero => rw [pow_zero,one_mul]; exact Walk.start.short hp hq hlow
    | succ i ih =>
      have he' : s^(i+1)*q = s*(s^i*q) := by rw [pow_succ',Nat.mul_assoc]
      apply (ih (by omega)).regular
      · rw [he']
        exact lt_mul_of_one_lt_left (Nat.mul_pos (Nat.pow_pos hs') (Nat.zero_lt_of_lt hp))
          (by omega)
      · obtain ⟨r,hr,hr',_,_⟩ := h.realize (hu (d-(i+1)) (Nat.sub_le _ _))
        have hh : s^(d-(i+1)) * (s^(i+1)*q) = T := by
          rw [← Nat.mul_assoc,← pow_add,Nat.sub_add_cancel hl,← he]
        rw [hr'] at hh
        exact (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hs') hh).symm ▸ hr
      · exact he'.le
  have hfull := all d le_rfl
  rw [← he] at hfull
  exact ⟨_,le_rfl,hfull⟩

lemma ordinary_route (hs : 3 ≤ s) (hp : 0 < P) (hf : s^d*F ∣ P) :
    Route s P (ratio s (d+1)*P) (d+1) 1 (ordinaryBlock s d P) :=
  (valid_chain hs hp hf).route hs (fun _ hi => chain_mem (Nat.lt_succ_of_le hi))
    (Nat.mul_le_mul_right _ (ratio_short hs d))

lemma extension_route (hs : 3 ≤ s) (hb : 0 < b) (hl : 2^l < 2*s^b)
    (hv : v=b*2^j) (hn : n=s^v) (hp : 0 < P)
    (hf : n^2*stock s b j l*F ∣ P) :
    Route s P (n*(ratio s (2*v+1)*P)) (3*v+1) 1 (extension s b j l P) := by
  unfold extension
  dsimp only
  rw [← hv,← hn]
  apply (valid_extension hs hb hl hv hn hp hf).route hs
  · intro i hi
    apply mem_union_left
    rw [← hv]
    exact chain_mem (Nat.lt_succ_of_le hi)
  · rw [hn,show 3*v=v+2*v by omega,pow_add]
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right P (ratio_short hs (2*v)))).trans
    exact le_of_eq (by ring)

end LocalTransfer.Dyadic.Profile.Tree
