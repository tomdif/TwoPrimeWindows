module
public import TwoPrimeWindows.ArcConcentration

/-!
# The regular polygons are sharp

Take sK-1 evenly spaced points, with equal weights. A closed arc
of length 1/s takes at most K points. At the next threshold apply
the same construction to K+1.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Cost

open Finset
open scoped Classical

namespace Arc

variable {s K p : ℕ}

lemma polygon_distance (hs : 2 ≤ s) (hk : 0 < K) (hp : p=s*K-1) (d : ℕ) :
    s*d ≤ p ↔ d < K := by
  have ht := Nat.mul_le_mul_right K hs
  have hs' : 0 < s := by omega
  rw [← Nat.mul_lt_mul_left hs']
  omega

theorem polygon (hs : 2 ≤ s) (hk : 0 < K) (hp : p=s*K-1) :
    Allowed s p (range p) (range K) ∧ Eligible s K 0 p (range K) ∧
      (∀ d ∈ range K, denom s K*d < K*p) ∧
      (∀ x < p, ((range p).filter fun y => s*dist p x y ≤ p).card ≤ K) := by
  have hh (d : ℕ) : s*d ≤ p ↔ d < K := polygon_distance hs hk hp d
  have he (d : ℕ) (hd : d ∈ range K) : denom s K*d < K*p := by
    have hl := mem_range.mp hd
    have hn : 1 ≤ s*K := Nat.mul_pos (by omega) hk
    apply (Nat.mul_le_mul_left (denom s K) (show d ≤ K-1 by omega)).trans_lt
    have hc : denom s K = p+s := by unfold denom; rw [mul_add,mul_one]; omega
    have hu : 0 < K*p := Nat.mul_pos hk (by
      have := Nat.mul_le_mul_right K hs
      omega)
    rw [hc,Nat.mul_sub,Nat.mul_one,add_mul,Nat.mul_comm p K]
    omega
  refine ⟨fun _ _ _ _ h => mem_range.mpr ((hh _).mp h),
    ⟨fun d hd => (hh d).mpr (mem_range.mp hd),.inr he⟩,he,?_⟩
  intro x hx
  simp only [hh]
  exact front hx K

theorem endpoint (hs : 2 ≤ s) (hk : 0 < K) :
    ∃ p, p = denom s K ∧ Allowed s p (range p) (range (K+1)) ∧
      (∀ d ∈ range (K+1), denom s K*d ≤ K*p) ∧
      ∀ x < p, (s*K-1)*((range p).filter fun y => s*dist p x y ≤ p).card <
        K*(range p).card := by
  let p := denom s K
  obtain ⟨ha,_,_,hu⟩ := polygon (p:=p) hs (Nat.succ_pos K) rfl
  refine ⟨p,rfl,ha,fun d hd => ?_,fun x hx => ?_⟩
  · rw [mul_comm]
    exact Nat.mul_le_mul_right p (Nat.le_of_lt_succ (mem_range.mp hd))
  apply (Nat.mul_le_mul_left _ (hu x hx)).trans_lt
  have hn : 1 ≤ s*K := Nat.mul_pos (by omega) hk
  have he : p = s*K-1+s := by unfold p denom; rw [mul_add,mul_one]; omega
  rw [card_range,he,mul_add K,mul_add _ K 1,mul_one,Nat.mul_comm (s*K-1) K,Nat.mul_comm K s]
  omega

end Arc

end LocalTransfer.Dyadic.Profile.Cost
