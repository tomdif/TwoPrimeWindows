module
public import TwoPrimeWindows.ArcConcentration

/-!
# From weighted arcs to signed integer differences

One common cluster of residues gives two-sided margins for every
difference, including differences crossing residue zero.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Cost

open Finset
open scoped Classical

namespace Arc

def slot (p : ℕ) (a : ℤ) : ℕ := (a % (p:ℤ)).toNat

variable {p s K c x y : ℕ} {a b : ℤ} {A B : Finset ℤ} {D : Finset ℕ}

lemma slot_cast (hp : 0 < p) (a : ℤ) :
    (slot p a:ℤ) = a % (p:ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

lemma slot_lt (hp : 0 < p) (a : ℤ) : slot p a < p := by
  have := Int.emod_lt_of_pos a (by omega : 0 < (p:ℤ))
  have := slot_cast hp a
  omega

lemma slot_rep (hp : 0 < p) (a : ℤ) : (p:ℤ) ∣ (slot p a:ℤ)-a := by
  rw [slot_cast hp,Int.emod_def]
  exact ⟨-(a/(p:ℤ)),by ring⟩

lemma dist_rep (hx : x < p) (y : ℕ) :
    (p:ℤ) ∣ (dist p x y:ℤ)-((y:ℤ)-x) := by
  unfold dist
  split
  · exact ⟨0,by omega⟩
  exact ⟨1,by omega⟩

lemma slot_diff (hp : 0 < p) (a b : ℤ) :
    (p:ℤ) ∣ (dist p (slot p a) (slot p b):ℤ)-(b-a) := by
  convert dvd_add (dist_rep (slot_lt hp a) (slot p b))
    (dvd_sub (slot_rep hp b) (slot_rep hp a)) using 1
  ring

lemma centered (hx : x < p) (a : ℤ) :
    (p:ℤ) ∣ (dist p x (slot p a):ℤ)-(a-x) := by
  have hp := Nat.zero_lt_of_lt hx
  convert dvd_add (dist_rep hx (slot p a)) (slot_rep hp a) using 1
  ring

lemma Eligible.close (h : Eligible s K c p D) (hx : x < p)
    (hd : ∀ b ∈ B, dist p x (slot p b) ∈ D) : Close s c p B := by
  intro a ha b hb
  let z : ℤ := (dist p x (slot p a):ℤ)-dist p x (slot p b)
  refine ⟨z,?_,?_⟩
  · convert dvd_sub (centered hx a) (centered hx b) using 1
    unfold z
    ring
  · have hu : z.natAbs ≤ max (dist p x (slot p a)) (dist p x (slot p b)) := by
      unfold z
      omega
    rcases le_max_iff.mp hu with he|he
    · exact (Nat.add_le_add_right (Nat.mul_le_mul_left s he) c).trans
        (h.margin _ (hd a ha))
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left s he) c).trans
      (h.margin _ (hd b hb))

theorem select (hs : 2 ≤ s) (hp : 0 < p) (he : Eligible s K c p D)
    (h : ∀ a ∈ A, ∀ b ∈ A, ∀ d : ℕ, (p:ℤ) ∣ (d:ℤ)-(b-a) → s*d ≤ p → d ∈ D) :
    ∃ B ⊆ A, K*A.card ≤ (s*K-1)*B.card ∧ Close s c p B := by
  have ha : Allowed s p (A.image (slot p)) D := by
    intro x hx y hy hh
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact h a ha b hb _ (slot_diff hp a b) hh
  obtain ⟨x,hx,B,hB,hb,hc⟩ := concentration hs hp
    (show ∀ a ∈ A, slot p a < p from fun _ _ => slot_lt hp _) he ha
  exact ⟨B,hB,hb,he.close hx hc⟩

end Arc

end LocalTransfer.Dyadic.Profile.Cost
