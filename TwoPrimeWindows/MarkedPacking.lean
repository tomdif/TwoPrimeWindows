module
public import TwoPrimeWindows.MarkedLower

/-!
# Circular packing with two free intervals

The multiplier grid is periodic. Orient a difference so its lower
free part is nonnegative. If necessary add one entire period to the
top free part. The intermediate marked digits remain zero.
-/
@[expose] public section
namespace TwoPrimeWindows.Marked

open Finset TwoPrimeWindows.Returns LocalTransfer.Dyadic.Profile.Tree
noncomputable section
variable {s v i j p k n u d H t : ℕ} {M U A : Finset ℕ}

variable {F G J a a' c c' : ℕ} {y : Fin d → ℝ}

/-- Real coordinates lying on a grid of denominator n. -/
def OnGrid (n : ℕ) (y : Fin d → ℝ) := ∀ i, ∃ z : ℤ, (n:ℝ)*y i = (z:ℝ)

theorem Covers.periodic (h : Covers s v M U) (hs : 3 ≤ s) :
    ∃ y : Fin U.card → ℝ, OnGrid (s^v) y ∧ RealCover s v M y := by
  have hs' : 0 < s := by omega
  let e := U.equivFin.symm
  refine ⟨fun i => ((e i).val:ℝ)/(↑(s^v:ℕ):ℝ),?_,?_⟩
  · intro i
    refine ⟨(e i).val,?_⟩
    rw [Int.cast_natCast]
    exact mul_div_cancel₀ _ (by positivity)
  intro k hk hv ha
  obtain ⟨u,hu,hdet⟩ := h k hk hv ha
  obtain ⟨i,hi⟩ := e.surjective ⟨u,hu⟩
  refine ⟨i,?_⟩
  dsimp only
  rw [hi]
  exact real_hit hs (Nat.pow_pos hs') hdet

lemma add_integer (z : ℤ) (w : ℝ) : circleDist (w+z) ≤ circleDist w := by
  have h : circleDist (z:ℝ) ≤ 0 := close_iff.mp ⟨z,by simp⟩
  exact (circleDist_add ..).trans (add_le_of_nonpos_right h)

lemma no_collision (hs : 0 < s) (hy : RealCover s v M y)
    (hk : 0 < k) (hv : k < s^v) (h : Allowed s M k)
    (ha : a = k+c ∨ (a+s^v = k+c ∧ OnGrid (s^v) y))
    (he : ∀ i, cell hs (a*y i) = cell hs (c*y i)) : False := by
  obtain ⟨i,hi⟩ := hy k hk hv h
  have hl := cell_close (he i)
  apply hi.not_gt
  rcases ha with h₁|⟨h₁,hg⟩
  · rw [h₁,Nat.cast_add,add_mul,add_sub_cancel_right] at hl
    exact hl
  obtain ⟨z,hz⟩ := hg i
  have ht : (a:ℝ)+↑(s^v:ℕ) = k+c := by exact_mod_cast h₁
  rw [show (k:ℝ)*y i = ((a:ℝ)*y i-c*y i)+z by
    rw [← hz]; linarith only [congrArg (fun z : ℝ => z*y i) ht]]
  exact (add_integer ..).trans_lt hl

/-- A block of G unmarked digits and one further digit with values
0 through s−2. All of it lies strictly below position F. -/
def Block (F G : ℕ) (M : Finset ℕ) :=
  ∃ i, i+G < F ∧ ∀ p ∈ M, p < i ∨ i+G ≤ p

def pair (s i F : ℕ) (a c : ℕ) := s^i*a+s^F*c

lemma pair_size (hs : 3 ≤ s) (hi : i+G < F) (ha : a < (s-1)*s^G) :
    s^i*a < s^F := by
  have hp : 0 < s := by omega
  have he : a < s^(G+1) := ha.trans_le (by
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (by omega))
  exact (Nat.mul_lt_mul_of_pos_left he (Nat.pow_pos hp)).trans_le (by
    rw [← pow_add]
    exact Nat.pow_le_pow_right hp (by omega))

lemma pair_allowed (hs : 3 ≤ s) (hm : M ⊆ range F) (hi : ∀ p ∈ M, p < i ∨ i+G ≤ p)
    (ha : a < (s-1)*s^G) (c : ℕ) :
    Allowed s M (pair s i F a c) := by
  have hp : 0 < s := by omega
  intro p h
  have hpF := mem_range.mp (hm h)
  obtain ⟨z,hz⟩ := Nat.pow_dvd_pow s (show p+1 ≤ F by omega)
  rw [pair,hz,mul_assoc,Nat.add_mul_mod_self_left]
  rcases hi p h with hl|hu
  · rw [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left
      (Nat.pow_dvd_pow s (by omega : p+1 ≤ i)) a)]
    exact Nat.mul_pos (by omega) (Nat.pow_pos hp)
  apply (Nat.mod_le ..).trans_lt
  apply (Nat.mul_lt_mul_of_pos_left ha (Nat.pow_pos hp)).trans_le
  rw [mul_left_comm,← pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp hu)

lemma pair_lt (hs : 3 ≤ s) (hi : i+G < F) (ha : a < (s-1)*s^G)
    (hc : c < s^J) : pair s i F a c < s^(F+J) := by
  have h₁ := pair_size hs hi ha
  have h₂ := Nat.mul_le_mul_left (s^F) hc
  rw [pair,pow_add]
  rw [Nat.mul_succ] at h₂
  omega

lemma separate (hs : 3 ≤ s) (hm : M ⊆ range F) (hi : i+G < F)
    (hf : ∀ p ∈ M, p < i ∨ i+G ≤ p)
    (hy : RealCover s (F+J) M y) (hg : J = 0 ∨ OnGrid (s^(F+J)) y)
    (ha : a < (s-1)*s^G) (hc : c < s^J) (hc' : c' < s^J) (haa : a' ≤ a)
    (he : ∀ l, cell (show 0 < s by omega) (↑(pair s i F a c)*y l) =
      cell (show 0 < s by omega) (↑(pair s i F a' c')*y l)) :
    (a,c) = (a',c') := by
  have hp : 0 < s := by omega
  have ha' : a-a' < (s-1)*s^G := by omega
  have hp₁ := Nat.pow_pos hp (n:=i)
  have hp₂ := Nat.pow_pos hp (n:=F)
  rcases le_or_gt c' c with hh|hh
  · by_contra hne
    have ht : 0 < pair s i F (a-a') (c-c') := by
      unfold pair
      by_cases ha' : a=a'
      · have h : 0 < c-c' := by simp [ha'] at hne; omega
        exact Nat.add_pos_right _ (Nat.mul_pos hp₂ h)
      have h : 0 < a-a' := by omega
      exact Nat.add_pos_left (Nat.mul_pos hp₁ h) _
    apply no_collision hp hy ht (pair_lt hs hi ha' (by omega)) (pair_allowed hs hm hf ha' _) _ he
    left
    unfold pair
    rw [Nat.mul_sub,Nat.mul_sub]
    have := Nat.mul_le_mul_left (s^i) haa
    have := Nat.mul_le_mul_left (s^F) hh
    omega
  · have ho : OnGrid (s^(F+J)) y := hg.resolve_left (by intro h; rw [h,pow_zero] at hc'; omega)
    have ht : 0 < pair s i F (a-a') (c+s^J-c') :=
      Nat.add_pos_right _ (Nat.mul_pos hp₂ (by omega))
    exfalso
    apply no_collision hp hy ht (pair_lt hs hi ha' (by omega)) (pair_allowed hs hm hf ha' _) _ he
    refine .inr ⟨?_,ho⟩
    unfold pair
    have ht' := Nat.mul_le_mul_left (s^F) (show c' ≤ c+s^J by omega)
    rw [Nat.mul_add] at ht'
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_add,pow_add]
    have := Nat.mul_le_mul_left (s^i) haa
    omega

theorem two_intervals (hs : 3 ≤ s) (hm : M ⊆ range F) (hb : Block F G M)
    (hy : RealCover s (F+J) M y) (hg : J = 0 ∨ OnGrid (s^(F+J)) y) :
    G+1+J ≤ d := by
  obtain ⟨i,hi,hf⟩ := hb
  have hp : 0 < s := by omega
  let A := range ((s-1)*s^G) ×ˢ range (s^J)
  let f : ℕ × ℕ → Fin d → Fin s := fun x l => cell hp (↑(pair s i F x.1 x.2)*y l)
  have hu : A.card ≤ (univ : Finset (Fin d → Fin s)).card := by
    apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
    rintro ⟨a,c⟩ hx ⟨a',c'⟩ hy' he
    simp only [mem_coe,A,mem_product,mem_range] at hx hy'
    rcases le_total a' a with ha|ha
    · exact separate hs hm hi hf hy hg hx.1 hx.2 hy'.2 ha (congrFun he)
    exact (separate hs hm hi hf hy hg hy'.1 hy'.2 hx.2 ha (congrFun he.symm)).symm
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hu
  have hx : s^(G+J) < s^d := by
    apply lt_of_lt_of_le _ hu
    unfold A
    rw [card_product,card_range,card_range,pow_add,mul_assoc]
    exact lt_mul_of_one_lt_left (by positivity) (by omega)
  have := (Nat.pow_lt_pow_iff_right (by omega : 1 < s)).mp hx
  omega

end
end TwoPrimeWindows.Marked
