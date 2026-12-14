module
public import TwoPrimeWindows.RegisterUnits
public import TwoPrimeWindows.RegisterTorsion

/-!
# Testing translation invariance using two torsion counts

The size of the first varying subfamily is bounded using just
the number of times killed by p and the number killed by p squared.
The rows are arbitrary integer-valued functions.
-/
@[expose] public section
noncomputable section
namespace LocalTransfer.Dyadic.Profile.Registers

open Finset
open scoped Classical

variable {G : Type*} [AddCommGroup G] [Fintype G]
  {ι : Type*} {S : Finset ι} {w : ι → G → ℤ} {p d t e : ℕ}

private lemma count_zero (n m : ℕ) (A : Type*) [AddCommGroup A] [Fintype A] :
    (∑ x : A, if n • x = 0 then (m:ℂ) else 0) = (torsion n A : ℂ) * m := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, torsion, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- Count the same character sum in both orders. -/
theorem torsion_dual (n : ℕ) (G : Type*) [AddCommGroup G] [Fintype G] :
    torsion n (AddChar G ℂ) = torsion n G := by
  have h : (torsion n (AddChar G ℂ) : ℂ) * Fintype.card G =
      (torsion n G : ℂ) * Fintype.card G := by
    calc
      _ = ∑ k : AddChar G ℂ, ∑ x : G, (n • k) x := by
        simp only [AddChar.sum_eq_ite,count_zero]
      _ = ∑ x : G, ∑ k : AddChar G ℂ, k (n • x) := by
        rw [sum_comm]
        simp only [AddChar.nsmul_apply,AddChar.map_nsmul_eq_pow]
      _ = _ := by simp only [AddChar.sum_apply_eq_ite,count_zero]
  exact Nat.cast_injective (R := ℂ) (mul_right_cancel₀
    (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') h)

private lemma two_counts (hp : p.Prime) (hd : torsion p G = p^d)
    (ht : torsion (p^2) G ≤ p^(d+t)) :
    killed p (⊤ : AddSubgroup (AddChar G ℂ)) ≤ p^d ∧
    killed p (multiples p (AddChar G ℂ)) ≤ p^t := by
  have ha : torsion p (AddChar G ℂ) = p^d := (torsion_dual p G).trans hd
  refine ⟨by rw [killed_top,ha],?_⟩
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hp.pos d)
  rw [← ha, torsion_sq,torsion_dual,torsion_dual,hd,← pow_add]
  exact ht

private lemma unit_ne {A : Type*} [AddCommGroup A] (hp : p.Prime)
    (hexp : ∀ y : A, p^e • y = 0) {z : ℤ} (hz : ¬ (p : ℤ) ∣ z)
    {k : A} (hk : k ≠ 0) : z • k ≠ 0 := by
  obtain ⟨u,he⟩ := undo hp hexp hz
  intro h
  have hv := he k
  rw [h,smul_zero] at hv
  exact hk hv.symm

/-- Every varying family of integer rows has a certificate involving
at most d + max(1,t) of them, regardless of the group exponent. -/
theorem small (hp : p.Prime) (hexp : ∀ y : G, p^e • y = 0)
    (hd : torsion p G = p^d) (ht : torsion (p^2) G ≤ p^(d+t))
    (hf : ¬ Stable S w) :
    ∃ T ⊆ S, T.Nonempty ∧ T.card ≤ d + max 1 t ∧ ¬ Stable T w := by
  obtain ⟨k,hk,hs,i,hi,hki⟩ := varies_iff.mp (mt stable_iff.mpr hf)
  let U := S.filter (fun j => k j ≠ 0)
  have hu : U ⊆ S := filter_subset ..
  have hn : U.Nonempty := ⟨i,mem_filter.mpr ⟨hi,hki⟩⟩
  have he : ∑ j ∈ U, k j = 0 := by
    rw [← hs]
    exact sum_subset hu fun j hj h => of_not_not fun a => h (mem_filter.mpr ⟨hj,a⟩)
  obtain ⟨ha,hb⟩ := two_counts hp hd ht
  obtain ⟨T,hsu,htn,hc,z,hz,hrel⟩ := shorten hp (dual_exponent hexp) ha hb hn he
  refine ⟨T,hsu.trans hu,htn,hc,mt stable_iff.mp (varies_iff.mpr
    ⟨fun j => z j • k j,?_,hrel,?_⟩)⟩
  · intro j hj
    exact coeff_unit hp hexp (w j) (k j) (hk j (hu (hsu hj))) (hz j hj)
  · obtain ⟨j,hj⟩ := htn
    exact ⟨j,hj,unit_ne hp (dual_exponent hexp) (hz j hj) (mem_filter.mp (hsu hj)).2⟩

theorem test (hp : p.Prime) (hexp : ∀ y : G, p^e • y = 0)
    (hd : torsion p G = p^d) (ht : torsion (p^2) G ≤ p^(d+t)) :
    (∀ T ⊆ S, Stable T w) ↔
      (∀ T ⊆ S, T.card ≤ d + max 1 t → Stable T w) := by
  refine ⟨fun h T hs _ => h T hs,fun h T hs => ?_⟩
  by_contra hf
  obtain ⟨V,hv,_,hc,he⟩ := small hp hexp hd ht hf
  exact he (h V (hv.trans hs) hc)

theorem bound (hp : p.Prime) (hexp : ∀ y : G, p^e • y = 0)
    (hd : torsion p G = p^d) (ht : torsion (p^2) G ≤ p^(d+t))
    (hf : ¬ Stable S w) (he : ∀ T ⊂ S, Stable T w) :
    S.card ≤ d + max 1 t := by
  obtain ⟨T,hs,_,hc,hT⟩ := small hp hexp hd ht hf
  have hh : S ⊆ T := of_not_not fun h => hT (he T ⟨hs,h⟩)
  exact (card_le_card hh).trans hc

end LocalTransfer.Dyadic.Profile.Registers
