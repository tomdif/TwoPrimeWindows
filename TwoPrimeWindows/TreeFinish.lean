module
public import TwoPrimeWindows.TreeRuns

/-!
# Six extensions followed by a row of ordinary blocks

This part of a stage supplies enough powers for the next one, and
alone accounts for the required cubic growth in the logarithm.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Tree

variable {s b j v l n G P : ℕ}

theorem finish_stage (hs : 3 ≤ s) (hb : 0 < b)
    (hl : s^b ≤ 2^l) (hl' : 2^l < 2*s^b)
    (hv : v=b*2^j) (hj : b=2^j) (hn : n=s^v) (hp : 0 < P)
    (hg : n^2*stock s b j l*G ∣ P) :
    ∃ T A, Traced s G P T (6*(2*2^j+l)+b) (6*(3*v+1)+b*(2*v+1)) (6+b) A ∧
      n^8*G ∣ T ∧ s^(b^3) ≤ T ∧ Carries s P T (s^(2*v+1)) A := by
  let R := ratio s (2*v+1)
  let W := stock s b j l
  have hs' : 0 < s := by omega
  have hr : 0 < R := ratio_pos ..
  have hn' : 0 < n := hn.symm ▸ Nat.pow_pos hs'
  have he (U : ℕ) (hu : 0 < U) (hw : n^2*W*G ∣ U) :
      ∃ A, Traced s G U (n*R*U) (2*2^j+l) (3*v+1) 1 A ∧ Carries s U (n*R*U) (s^(2*v+1)) A := by
    rw [Nat.mul_assoc]
    exact ⟨extension s b j l U,
      ⟨⟨extension_segment hs hb hl' hv hn hu hw,extension_budget hs hb hl' hv hn hu hw⟩,
        extension_route hs hb hl' hv hn hu hw⟩,
      fun _ _ h hx ha => extension_carry hs hb hl hl' hv hn hu hw hx ha h⟩
  obtain ⟨A,hA,ha⟩ := repeat_blocks hs' he hp hg 6 (by decide)
  let U := (n*R)^6*P
  have hu : n^8*G ∣ U := by
    have h₂ : n^2*G ∣ P := dvd_trans
      (mul_dvd_mul (dvd_mul_right _ _) (dvd_refl _)) hg
    have h₆ : n^6 ∣ (n*R)^6 := pow_dvd_pow_of_dvd (dvd_mul_right ..) _
    rw [show n^8*G = n^6*(n^2*G) by ring]
    exact mul_dvd_mul h₆ h₂
  have hc (V : ℕ) (hp' : 0 < V) (hf : s^(2*v)*G ∣ V) :
      ∃ B, Traced s G V (R*V) 1 (2*v+1) 1 B ∧ Carries s V (R*V) (s^(2*v+1)) B :=
    ⟨ordinaryBlock s (2*v) V,⟨⟨ordinary_segment hs hp' hf,ordinary_budget hs hp' hf⟩,
      ordinary_route hs hp' hf⟩,
      fun _ _ h hx ha => ordinary_carry hs hp' hf hx ha h⟩
  have hf : s^(2*v)*G ∣ U := by
    rw [Nat.mul_comm 2 v,pow_mul,← hn]
    exact dvd_trans (mul_dvd_mul (pow_dvd_pow _ (by decide : 2 ≤ 8)) (dvd_refl _)) hu
  obtain ⟨B,hB,hc'⟩ := repeat_blocks hs' hc hA.pos hf b hb
  rw [Nat.mul_one] at hB
  refine ⟨R^b*U,A ∪ B,hA.append hB hs',dvd_mul_of_dvd_right hu _,?_,
    ha.append hc' hA.lt.le⟩
  have h₁ : s^v ≤ R := (Nat.pow_le_pow_right hs' (show v ≤ 2*v by omega)).trans
    (ratio_lt_le hs _).1.le
  rw [show b^3 = v*b by rw [hv,← hj]; ring,pow_mul]
  exact (Nat.pow_le_pow_left h₁ _).trans (Nat.le_mul_of_pos_right _ hA.pos)

end LocalTransfer.Dyadic.Profile.Tree
