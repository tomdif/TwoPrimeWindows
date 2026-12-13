module
public import TwoPrimeWindows.ArcInteger
public import TwoPrimeWindows.CostKnown

/-!
# Partial recovery at a tested modulus

A certificate can restrict the number of distinct absolute offsets
or just keep them away from the ends of the closed miss arc. We only
need offsets which themselves fit in that arc.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Cost

open Finset
open scoped Classical

/-- Possible magnitudes of small displacements from a. -/
def Offset (s : ℕ) (Q : Set ℕ) (a : ℤ) (M p X d : ℕ) : Prop :=
  ∃ b z : ℤ, Survives s Q a M X b ∧ (p:ℤ) ∣ z-(b-a) ∧ s*z.natAbs ≤ p ∧ z.natAbs=d

/-- One certificate bounds the set of possible small displacements. -/
def Captures (s K : ℕ) (Q : Set ℕ) (a : ℤ) (M p X : ℕ) : Prop :=
  ∃ D, Arc.Eligible s K (s*a.natAbs) p D ∧ ∀ d, Offset s Q a M p X d → d ∈ D

/-- The open threshold K/(s(K+1)-1) for small displacements. -/
def Narrow (s K : ℕ) (Q : Set ℕ) (a : ℤ) (M p X : ℕ) :=
  ∀ d, Offset s Q a M p X d → Arc.denom s K*d < K*p

variable {Q : Set ℕ} {a : ℤ} {s K p M W X Y d : ℕ} {B : Finset ℤ}

lemma Arc.denom_eq (hs : 2 ≤ s) (K : ℕ) :
    Arc.denom s K = s*K+(s-1) := by unfold Arc.denom; rw [mul_add,mul_one]; omega

lemma Arc.margin (hs : 2 ≤ s) {c : ℕ} (hc : Arc.denom s K*c ≤ p)
    (hd : Arc.denom s K*d < K*p) : s*d+c ≤ p := by
  let v := Arc.denom s K
  have he : v = s*K+(s-1) := Arc.denom_eq hs _
  apply Nat.le_of_mul_le_mul_left _ (show 0 < v by omega)
  have hp : p ≤ (s-1)*p := Nat.le_mul_of_pos_left p (by omega)
  calc
    _ = s*(v*d)+v*c := by ring
    _ ≤ s*(K*p)+(s-1)*p := Nat.add_le_add (Nat.mul_le_mul_left _ hd.le) (hc.trans hp)
    _ = _ := by rw [he]; ring

lemma Narrow.capture (h : Narrow s K Q a M p X) (hs : 2 ≤ s)
    (hc : Arc.denom s K*(s*a.natAbs) ≤ p) :
    Captures s K Q a M p X := by
  let D := (range (p+1)).filter (Offset s Q a M p X)
  refine ⟨D,⟨fun d hd => Arc.margin hs hc (h _ (mem_filter.mp hd).2),
    .inr (fun d hd => h _ (mem_filter.mp hd).2)⟩,?_⟩
  intro d hd
  refine mem_filter.mpr ⟨mem_range.mpr ?_,hd⟩
  obtain ⟨b,z,_,_,hz,rfl⟩ := hd
  exact Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left _ (by omega : 0 < s)).trans hz)

lemma Recovers.narrow (h : Recovers s Q a M p X) (hs : 2 ≤ s) (hp : 0 < p)
    (hk : 0 < K) : Narrow s K Q a M p X := by
  rintro d ⟨b,z,hb,hd,hz,rfl⟩
  have he : (p:ℤ) ∣ z := by simpa using dvd_add hd (h b hb.1 hb.2)
  have hz' : z=0 := by
    by_contra hn
    have := Int.natAbs_le_of_dvd_ne_zero he hn
    have := Nat.mul_le_mul_right z.natAbs hs
    omega
  rw [hz',Int.natAbs_zero,mul_zero]
  exact Nat.mul_pos hk hp

lemma Captures.mono {U : ℕ} (h : Captures s K Q a M p X)
    (hd : M ∣ W) (hu : X ≤ U) : Captures s K Q a W p U := by
  obtain ⟨D,hD,h⟩ := h
  refine ⟨D,hD,?_⟩
  rintro d ⟨b,z,hb,hz,he,h₁⟩
  exact h _ ⟨b,z,⟨dvd_trans (by exact_mod_cast hd) hb.1,
    fun q hq hl => hb.2 q hq (hl.trans hu)⟩,hz,he,h₁⟩

lemma Base.offset (ha : Base s Q a M Y) (hy : Y < p) {b : ℤ}
    (hd : (M:ℤ) ∣ b) (hb : ∀ q ∈ Q, Y < q → q ≤ X → q ≠ p →
       Small s (s*a.natAbs) q b)
    (hr : (p:ℤ) ∣ (d:ℤ)-b) (he : s*d ≤ p) :
    Offset s Q a M p X d := by
  have go (z : ℤ) (hm : (M:ℤ) ∣ z)
      (hh : ∀ q ∈ Q, Y < q → q ≤ X → q ≠ p → Small s (s*a.natAbs) q z)
      (ht : Small s 0 p (a+z)) : Survives s Q a M X (a+z) := by
    refine ⟨by simpa using hm,fun q hq hl => ?_⟩
    by_cases e : q = p
    · exact e.symm ▸ ht
    rcases lt_or_ge Y q with h|h
    · exact (hh q hq h hl e).translate
    exact ha.early hm hq h
  have hs : Small s 0 p b := ⟨d,hr,by simpa using he⟩
  rcases hs.either (ha.reserve.trans hy.le) with ht|ht
  · exact ⟨a+b,d,go b hd hb ht,by simpa using hr,by simpa using he,by simp⟩
  exact ⟨a+ -b,-(d:ℤ),go (-b) (dvd_neg.mpr hd)
    (fun q hq h₁ h₂ h₃ => (hb q hq h₁ h₂ h₃).neg) ht,
    by simpa [sub_eq_add_neg,add_comm] using dvd_neg.mpr hr,by simpa using he,by simp⟩

theorem Captures.select (h : Captures s K Q a M p X) (hs : 2 ≤ s)
    (ha : Base s Q a M Y) (hy : Y < p) (hm : Multiples M B)
    (hb : ∀ q ∈ Q, Y < q → q ≤ X → q ≠ p → Close s (s*a.natAbs) q B) :
    ∃ C ⊆ B, K*B.card ≤ (s*K-1)*C.card ∧ Close s (s*a.natAbs) p C := by
  obtain ⟨D,he,hD⟩ := h
  apply Arc.select hs (Nat.zero_lt_of_lt hy) he
  intro x hx y hy' d hd hh
  exact hD _ (ha.offset hy (dvd_sub (hm y hy') (hm x hx))
    (fun q hq h₁ h₂ h₃ => hb q hq h₁ h₂ h₃ y hy' x hx) hd hh)

end LocalTransfer.Dyadic.Profile.Cost
