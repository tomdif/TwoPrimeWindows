module
public import TwoPrimeWindows.MarkedPacking
public import TwoPrimeWindows.MarkedLeading

/-!
# Exact closed-grid cost and one marked position

With just one mark, the closed-grid minimum is the whole length.
A real detector only has to pay the longer of the two free lengths,
up to an additive logarithm.
-/
@[expose] public section
namespace TwoPrimeWindows.Marked

open Finset TwoPrimeWindows.Returns LocalTransfer.Dyadic.Profile.Tree
noncomputable section
variable {s v i j p k n u d H t : ℕ} {M U A : Finset ℕ}

variable {J : ℕ}

lemma nonzero_fraction (hs : 0 < s) (h : ¬s ∣ k) :
    1/(s:ℝ) ≤ circleDist ((k:ℝ)/s) := by
  have hp : (0:ℝ) < s := by exact_mod_cast hs
  have hz (z : ℤ) : 1/(s:ℝ) ≤ |(k:ℝ)/s-(z:ℝ)| := by
    have ha : (k:ℤ)-(s:ℤ)*z ≠ 0 := fun he =>
      h (by exact_mod_cast (show (s:ℤ) ∣ k from ⟨z,sub_eq_zero.mp he⟩))
    have hh : (1:ℤ) ≤ |(k:ℤ)-(s:ℤ)*z| := by have := abs_pos.mpr ha; omega
    rw [div_le_iff₀ hp,← abs_of_pos hp,← abs_mul,abs_of_pos hp,sub_mul,div_mul_cancel₀ _ hp.ne',
      mul_comm (z:ℝ)]
    exact_mod_cast hh
  exact hz _

lemma full_closed (hs : 3 ≤ s) (v : ℕ) (M : Finset ℕ) :
    ∃ y : Fin v → ℝ, OnGrid (s^v) y ∧ RealCover s v M y := by
  let y : Fin v → ℝ := fun i => 1/(s:ℝ)^(i.val+1)
  have hp : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  refine ⟨y,?_,?_⟩
  · intro i
    obtain ⟨z,hz⟩ := Nat.pow_dvd_pow s (show i.val+1 ≤ v from i.isLt)
    refine ⟨z,?_⟩
    rw [hz,Nat.cast_mul,Nat.cast_pow,Int.cast_natCast]
    unfold y
    field_simp
  intro k hk hv _
  obtain ⟨i,hi,hlo,hhi⟩ := first_digit hk hv
  obtain ⟨a,ha⟩ := hlo
  have hn : ¬ s ∣ a := by
    rintro ⟨z,hz⟩
    exact hhi ⟨z,by rw [ha,hz,pow_succ,mul_assoc]⟩
  refine ⟨⟨i,hi⟩,?_⟩
  change 1/(s:ℝ) ≤ circleDist (k * (1/(s:ℝ)^(i+1)))
  rw [ha,Nat.cast_mul,Nat.cast_pow,
    show (s:ℝ)^i * a * (1/(s:ℝ)^(i+1)) = (a:ℝ)/s by rw [pow_succ]; field_simp]
  exact nonzero_fraction (by omega) hn

/-- One forbidden top digit suffices to see the full cost on the
periodic grid, wherever that digit is placed. -/
theorem one_grid (hs : 3 ≤ s) (p J : ℕ) :
    (∃ y : Fin (p+1+J) → ℝ, OnGrid (s^(p+1+J)) y ∧ RealCover s (p+1+J) {p} y) ∧
    ∀ d, ∀ y : Fin d → ℝ, OnGrid (s^(p+1+J)) y → RealCover s (p+1+J) {p} y →
      p+1+J ≤ d := by
  refine ⟨full_closed hs _ _,?_⟩
  intro d y h hy
  have hm : {p} ⊆ range (p+1) := singleton_subset_iff.mpr (mem_range.mpr (by omega))
  have hb : Block (p+1) p {p} := ⟨0,by simp,by simp⟩
  exact two_intervals hs hm hb hy (.inr h)

theorem one_real (hs : 3 ≤ s) (p J : ℕ) :
    (∃ d ≤ 4+cost s (max p J+1)+cost s 0, ∃ y : Fin d → ℝ, RealCover s (p+1+J) {p} y) ∧
    ∀ d, ∀ y : Fin d → ℝ, RealCover s (p+1+J) {p} y → max (p+1) J ≤ d := by
  have hm : {p} ⊆ range (p+1+J) := singleton_subset_iff.mpr (mem_range.mpr (by omega))
  have hh : Spans (p+1+J) (max p J) {p} := fun j hj =>
    ⟨p,mem_singleton_self _,by omega,by omega⟩
  constructor
  · have hc : (thin 1 (insert (p+1+J) {p})).card ≤ 2 :=
      (card_le_card (thin_sub ..)).trans ((card_insert_le ..).trans (by simp))
    exact extended hs hm hh (by decide : 0 < 1) hc
  intro d y hy
  have hb : Block (p+1+J) p {p} := ⟨0,by omega,by simp⟩
  have ht : Free (p+1+J) J {p} := ⟨p+1,le_rfl,by simp⟩
  have hl := two_intervals (J:=0) hs hm hb hy (.inl rfl)
  exact max_le hl (gap_lower hs ht hy)

end
end TwoPrimeWindows.Marked
