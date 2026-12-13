module
public import TwoPrimeWindows.ReturnTheorem
public import TwoPrimeWindows.ReturnCapacity

/-!
# Calibration for the uniform return proportion

Bigger logarithmic parameters pay for the larger universe of records.
The digit parameter in the sparse operation stays at its original scale.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Scale
variable {s d b D B : ℕ}

def wide (s d b D B : ℕ) : Budget :=
  { budget (32*s) d b D B with m := X s }

lemma Fits.enlarge (p : Fits s d b D B) : Fits (32*s) d b D B := by
  have hs := p.large
  refine ⟨by omega,p.dim,p.base,p.degree,p.width,p.room.trans ?_⟩
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (by omega : s ≤ 32*s)) _

lemma Fits.wide_valid (p : Fits s d b D B) : (wide s d b D B).Valid d b := by
  have hm : (X s:ℝ) ≤ (X (32*s):ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : s ≤ 32*s)
  have h := p.enlarge.valid
  refine ⟨h.threshold,h.degree,h.length,?_,h.record,h.precision,h.boxes,h.size⟩
  have z := p.enlarge.sparse
  refine ⟨X_pos _,z.binary,z.scaled,z.tau,z.total,?_,?_,z.split,z.cheap,z.bcap,p.sparse.scap⟩
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hm
      (mul_nonneg (by positivity) z.tau)) z.small
  · apply le_trans _ z.decay
    simp only [wide,budget]
    gcongr

lemma wide_cost (s d b D B : ℕ) :
    (wide s d b D B).bound d ≤ 32^4 * (budget s d b D B).bound d := by
  simp only [wide,budget,Budget.bound,Budget.cost,Budget.runs,Budget.singles]
  ring_nf
  omega

lemma Fits.wide_paid (p : Fits s d b D B) :
    (wide s d b D B).bound d ≤ 32^4 * length s :=
  (wide_cost ..).trans (Nat.mul_le_mul_left _ p.paid.le)

lemma Fits.wide_bound (p : Fits s d b D B) :
    (wide s d b D B).bound d ≤ X s ^ 18 := by
  apply p.wide_paid.trans
  rw [show 18=2+16 by decide,pow_add]
  exact Nat.mul_le_mul (le_trans (by decide : 32^4 ≤ (4096:ℕ)^2)
    (Nat.pow_le_pow_left (X_min p.large) _)) (length_lt p.large).le

lemma Fits.wide_length (p : Fits s d b D B) :
    X s ^ 256 ≤ (wide s d b D B).v := by
  have hs := p.large
  change _ ≤ 10^14 * (X (32*s))^8 * (32*s)^4
  rw [show X (32*s) = (X s)^32 from pow_X ..,← pow_mul]
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 10^14)).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))

lemma Fits.wide_R (p : Fits s d b D B) :
    (wide s d b D B).R ≤ X s ^ 7 := by
  have hx : 32 ≤ X s := le_trans (by decide) (X_min p.large)
  change 16*(32*s)*d ≤ _
  rw [show 16*(32*s)*d = 32*(16*s*d) by ring,pow_succ']
  exact Nat.mul_le_mul hx p.mult

lemma Fits.wide_energy (p : Fits s d b D B) :
    8*(wide s d b D B).a*d+(wide s d b D B).bound d ≤ (↑(X s ^ 22 : ℕ) : ℝ) := by
  have h := X_min p.large
  have ha : 8*(32*(32*s))*d ≤ X s ^ 7 := by
    have hc : 512 ≤ X s := by omega
    rw [show 8*(32*(32*s))*d = 512*(16*s*d) by ring,pow_succ']
    exact Nat.mul_le_mul hc p.mult
  have h₁ := ha.trans (Nat.pow_le_pow_right (X_pos s) (by decide : 7 ≤ 18))
  have h₂ : 2*X s^18 ≤ X s^22 :=
    (Nat.mul_le_mul_right _ (by omega : 2 ≤ X s)).trans
      ((pow_succ' (X s) 18).symm.le.trans
        (Nat.pow_le_pow_right (X_pos s) (by decide : 19 ≤ 22)))
  change 8*(32*((↑(32*s:ℕ)):ℝ))*d+_ ≤ _
  exact_mod_cast (show 8*(32*(32*s))*d+(wide s d b D B).bound d ≤ X s ^ 22 by
    have := p.wide_bound
    omega)

lemma Fits.wide_letters (p : Fits s d b D B) :
    (wide s d b D B).R*((X s^50)^2*(X s^22)) + d*(2*B+1) ≤ (wide s d b D B).v := by
  have hx := X_min p.large
  have ht : 2*B+1 ≤ X s ^ 5 := by
    have hh : 1 ≤ B := p.deg.trans p.width
    rw [pow_succ']
    exact le_trans (by omega : 2*B+1 ≤ 3*B) (Nat.mul_le_mul (by omega) p.width_le)
  have hu : d*(2*B+1) ≤ X s ^ 129 := by
    apply (Nat.mul_le_mul p.dim_le ht).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (X_pos s) (by decide)
  have hv : (wide s d b D B).R*((X s^50)^2*(X s^22)) ≤ X s ^ 129 := by
    apply (Nat.mul_le_mul_right _ p.wide_R).trans
    rw [← pow_mul,← pow_add,← pow_add]
  apply le_trans _ p.wide_length
  apply (Nat.add_le_add hv hu).trans
  rw [← two_mul]
  apply (Nat.mul_le_mul_right _ (by omega : 2 ≤ X s)).trans
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (X_pos s) (by decide)

theorem Fits.capacity (p : Fits s d b D B) :
    (wide s d b D B).Capacity d b (X s^22) (X s^50) (1/(X s:ℝ)^32) := by
  have hx := X_min p.large
  have hp := real_X_pos s
  have hb : (b:ℝ) ≤ (X s:ℝ)^4 := by exact_mod_cast p.base_le
  refine ⟨Nat.pow_pos (X_pos _),?_,?_,p.wide_energy,p.wide_letters,?_,?_,?_⟩
  · exact p.base_le.trans ((Nat.pow_le_pow_right (X_pos s)
      (by decide : 4 ≤ 256)).trans p.wide_length)
  · have hh : 1 ≤ X s^18 := Nat.pow_pos (X_pos _)
    apply le_trans _ p.wide_length
    apply le_trans (b:=4*X s^18) (by have := p.wide_bound; omega)
    apply (Nat.mul_le_mul_right _ (by omega : 4 ≤ X s)).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (X_pos s) (by decide)
  · have hr : ((wide s d b D B).R:ℝ) ≤ (X s:ℝ)^7 := by exact_mod_cast p.wide_R
    have hh := absorb (m:=18) p.large (by norm_num : (2:ℝ) ≤ 4096)
      (by norm_num) hr (by decide)
    rw [Nat.cast_pow]
    field_simp
    linarith only [hh]
  · have hz := absorb (m:=32) p.large (by norm_num : (3:ℝ) ≤ 4096)
      (by norm_num) hb (by decide)
    have hpos : (0:ℝ) < b := by exact_mod_cast p.base
    field_simp
    linarith only [hz,hpos]
  · have hs : (b:ℝ)^2 ≤ (X s:ℝ)^4 := by exact_mod_cast p.square
    have hu : 1+(b:ℝ)^2*(X s:ℝ)^22 ≤ (X s:ℝ)^27 := by
      have hm : (b:ℝ)^2*(X s:ℝ)^22 ≤ (X s:ℝ)^26 := by
        rw [show 26=4+22 by decide,pow_add]
        exact mul_le_mul_of_nonneg_right hs (by positivity)
      have lo : 1 ≤ (X s:ℝ)^26 := one_le_pow₀ (by linarith only [real_X p.large])
      apply le_trans (b:=2*(X s:ℝ)^26) (by linarith only [lo,hm])
      rw [pow_succ' _ 26]
      exact mul_le_mul_of_nonneg_right (by linarith only [real_X p.large]) (by positivity)
    have hh := absorb (m:=32) p.large (le_refl (4096:ℝ)) (by norm_num) hu (by decide)
    rw [Nat.cast_pow]
    field_simp
    linarith only [hh]

end Scale

end
end TwoPrimeWindows.Returns
