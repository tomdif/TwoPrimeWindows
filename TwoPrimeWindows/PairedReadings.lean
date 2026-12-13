module
public import TwoPrimeWindows.PairedDetector
public import TwoPrimeWindows.TreePrepare

/-!
# Realizing the detector by reciprocal integers

At the end of a list we may select either sign of the representative.
The same sign is then used for every test in the list, including tests
that divide an intermediate modulus.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Paired

open _root_.LocalTransfer.Dyadic.Profile.Tree Finset

variable {s c d m V W u F P T Q E v Y : ℕ} {x : Profile} {a t : ℤ} {U A : Finset ℕ}

def mainList (s c d V : ℕ) := chain s (d+1) ∪ (chain 2 (c+1) ∪ {V})
def front (s d : ℕ) := chain s d ∪ {2}

/-- Both signs of the last representative give the same strict tests. -/
def Listens (s Q : ℕ) (A : Finset ℕ) (t : ℤ) :=
  ∀ q ∈ A, ∀ v : ℕ, Q=v*q → Strict s Q ((v:ℤ)*t)

lemma scaled (hv : 0 < v) (hh : Strict s Q t) : Strict s (v*Q) (v*t) := by
  obtain ⟨r,hr,h₁,h₂⟩ := hh
  have hp : (0:ℤ) < v := by omega
  refine ⟨v*r,?_,?_⟩
  · rw [Int.natCast_mul,← mul_sub]
    exact mul_dvd_mul (dvd_refl _) hr
  rw [Int.natCast_mul]
  constructor <;> linarith only [mul_lt_mul_of_pos_left h₁ hp,mul_lt_mul_of_pos_left h₂ hp]

lemma listen (hq : 0 < Q) (ht : x.represents Q t) (hh : clear x s A) :
    Listens s Q A t := by
  intro q hq' v he
  have hv : 0 < v := Nat.pos_of_ne_zero (by intro hz; rw [hz,zero_mul] at he; omega)
  have hp : 0 < q := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at he; omega)
  have hd := ht.down hp hq (by rw [he]; exact dvd_mul_left _ _)
  have hs : Strict s q t := (hh q hq').congr (by
    unfold represents at hd
    simpa using dvd_neg.mpr hd)
  rw [he]
  exact scaled hv hs

lemma Listens.neg (h : Listens s Q A t) : Listens s Q A (-t) := by
  intro q hq v he
  rw [mul_neg]
  exact (h q hq v he).neg

lemma Listens.subset (h : Listens s Q A t) {B : Finset ℕ} (hb : B ⊆ A) :
    Listens s Q B t := fun q hq => h q (hb hq)

lemma Listens.on_list (h : Listens s Q (readings Q U) t)
    (hr : usable F P Q U) (hv : v ∈ U) : Strict s Q ((v:ℤ)*t) := by
  obtain ⟨q,hq,he,_⟩ := hr.realize hv
  exact h q hq v he

lemma Listens.main (h : Listens s Q (readings Q (mainList s c d V)) t)
    (hr : usable F P Q (mainList s c d V)) : Observed s c d V Q t := by
  refine ⟨fun i hi => ?_,fun i hi => ?_,h.on_list hr (mem_union_right _
    (mem_union_right _ (mem_singleton_self _)))⟩
  · simpa only [Int.natCast_pow] using h.on_list hr
      (mem_union_left _ (chain_mem (show i < d+1 by omega)))
  · simpa only [Int.natCast_pow,Nat.cast_ofNat] using h.on_list hr
      (mem_union_right _ (mem_union_left _ (chain_mem (show i < c+1 by omega))))

lemma Listens.front (h : Listens s Q (readings Y (front s d)) t)
    (hr : usable F P Y (front s d)) (he : Q=W*Y) (hv : v ∈ front s d) :
    Strict s Q (v*(W*t)) := by
  obtain ⟨q,hq,hr',_⟩ := hr.realize hv
  have hx := h q hq (W*v) (by rw [he,hr',Nat.mul_assoc])
  rw [Int.natCast_mul,mul_comm (W:ℤ),mul_assoc] at hx
  exact hx

lemma carry_by_sign (hs : 0 < E) (hq : 0 < Q) (hd : E ∣ Q) (hl : Q ∈ A)
    (h : ∀ t a : ℤ, 0 ≤ t → (s:ℤ)*t < Q → (E:ℤ) ∣ t-a →
      (W+1)*a.natAbs < E → Listens s Q A t → t=a)
    (hh : clear x s A) (ha : x.represents E a) (hb : (W+1)*a.natAbs < E) :
    x.represents Q a := by
  obtain ⟨r,hr,hsmall⟩ := representative (hh Q hl)
  have hr' := (hr.down hs hq hd).diff ha
  have hsig := listen hq hr hh
  rw [← Int.natAbs_natCast s,← Int.natAbs_mul] at hsmall
  have ht : r=a := by
    rcases le_or_gt 0 r with hy|hy
    · exact h r a hy (by omega) hr' hb hsig
    · exact neg_inj.mp (h (-r) (-a) (by omega) (by rw [mul_neg]; omega)
        (by rw [show -r - -a = -(r-a) by ring]; exact dvd_neg.mpr hr')
        (by simpa using hb) hsig.neg)
  exact ht ▸ hr

end LocalTransfer.Dyadic.Profile.Paired
