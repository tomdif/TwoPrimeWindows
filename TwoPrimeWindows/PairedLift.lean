module
public import TwoPrimeWindows.PairedReadings

/-!
# Propagation through both lists

The intermediate point Y=T/W divides the end T. The old end P need
not divide Y. Only the divisibility between P and T is used for the
old representative.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Paired

open _root_.LocalTransfer.Dyadic.Profile.Tree Finset

variable {s c d m V W u F P T Q E Y L : ℕ} {a : ℤ}

lemma main_one (s c d V : ℕ) : 1 ∈ mainList s c d V :=
  mem_union_left _ (chain_one _ (Nat.succ_pos _))

lemma final_test {U : Finset ℕ} (h : 1 ∈ U) (Q : ℕ) : Q ∈ readings Q U :=
  mem_image.mpr ⟨1,h,Nat.div_one _⟩

lemma near_of_short (h : (W+1)*a.natAbs < E) (he : Q=L*E) (hp : 0 < L) :
    Near W Q (L*a) := by
  have h₁ : ((W:ℤ)+1)*L*(a.natAbs:ℤ) < Q := by
    have hx : (W+1)*L*a.natAbs < Q := by
      rw [he,show (W+1)*L*a.natAbs=L*((W+1)*a.natAbs) by ring]
      exact Nat.mul_lt_mul_of_pos_left h hp
    exact_mod_cast hx
  have hpos : (0:ℤ) ≤ ((W:ℤ)+1)*L := by positivity
  unfold Near
  rw [← mul_assoc]
  have h₂ := mul_le_mul_of_nonneg_left (show -(a.natAbs:ℤ) ≤ a by omega) hpos
  exact ⟨by linarith only [h₁,h₂],
    (mul_le_mul_of_nonneg_left (by omega : a ≤ (a.natAbs:ℤ)) hpos).trans_lt h₁⟩

namespace Setup
variable (p : Setup s c d m V W u)
include p

lemma supply_carry (hp : 0 < P) (he : T=W*P)
    (h : usable F P T (mainList s c d V)) :
    Carries s P T (W+1) (readings T (mainList s c d V)) := by
  have hd : P ∣ T := by rw [he]; exact dvd_mul_left _ _
  have hl := final_test (main_one s c d V) T
  have ht : 0 < T := (h.segment hp hd (main_one ..)).pos
  intro x a hx ha hb
  refine carry_by_sign hp ht hd hl ?_ hx ha hb
  intro t b h₀ hu hm hh hq
  exact p.supply_unique ht h₀ hu (hq.main h) hm he hh

theorem extension_carry (hp : 0 < P) (he : T=(s^d*u)*P) (hy : T=W*Y)
    (h : usable F P Y (front s d)) (hl : usable F Y T (mainList s c d V)) :
    Carries s P T (W+1)
      (readings Y (front s d) ∪ readings T (mainList s c d V)) := by
  have hd : P ∣ T := by rw [he]; exact dvd_mul_left _ _
  have hx : T ∈ readings Y (front s d) ∪ readings T (mainList s c d V) :=
    mem_union_right _ (final_test (main_one ..) T)
  have hs := p.pos
  have hu : 0 < u := hs.trans_le p.ratio_lower
  have hm : 0 < s^d*u := by positivity
  have ht : 0 < T := by rw [he]; positivity
  intro x a hv ha hb
  refine carry_by_sign hp ht hd hx ?_ hv ha hb
  intro t b h₀ h₁ hg hq htst
  have hz := htst.subset subset_union_left
  have hobs := (htst.subset subset_union_right).main hl
  have h₂ (i : ℕ) (hi : i < d) : Strict s T ((s:ℤ)^i*(W*t)) := by
    simpa only [Int.natCast_pow] using hz.front h hy (mem_union_left _ (chain_mem hi))
  have h₃ : Strict s T (2*(W*t)) := by
    simpa only [Nat.cast_ofNat] using hz.front h hy (mem_union_right _ (mem_singleton_self _))
  have hn := near_of_short hq he hm
  rw [Int.natCast_mul,Int.natCast_pow] at hn
  have hd' : (T:ℤ) ∣ (s:ℤ)^d*u*t-(s:ℤ)^d*u*b := by
    rw [← mul_sub,he,Int.natCast_mul,Int.natCast_mul,Int.natCast_pow]
    exact mul_dvd_mul (dvd_refl _) hg
  exact mul_left_cancel₀ (by positivity : (s:ℤ)^d*u ≠ 0)
    (p.two_chains ht h₀ h₁ hobs h₂ h₃ hd' hn)

end Setup

end LocalTransfer.Dyadic.Profile.Paired
