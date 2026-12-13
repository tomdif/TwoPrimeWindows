module
public import TwoPrimeWindows.MarkedDigits

/-!
# Lower bounds for the real and grid problems

A free interval gives a separated set of size s^H. Independently,
the binary words are allowed for every placement of the marks, so the
return theorem gives the second lower bound.
-/
@[expose] public section
namespace TwoPrimeWindows.Marked

open Finset TwoPrimeWindows.Returns LocalTransfer.Dyadic.Profile.Tree
noncomputable section
variable {s v i j p k n u d H t : ℕ} {M U A : Finset ℕ}

/-- Converting the integral endpoint convention into a closed
distance bound does not use a perturbation. -/
lemma real_hit (hs : 3 ≤ s) (hn : 0 < n) (h : Detects s n k u) :
    1/(s:ℝ) ≤ circleDist (k*((u:ℝ)/n)) := by
  have hp : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hleft : (n:ℝ) ≤ (s:ℝ)*↑(u*k%n) := by exact_mod_cast h.1
  have hright : (s:ℝ)*↑(u*k%n) < ((s:ℝ)-1)*n := by
    have hh : (s:ℝ)*↑(u*k%n) < ((↑(s-1:ℕ)):ℝ)*n := by exact_mod_cast h.2
    rwa [Nat.cast_sub (by omega),Nat.cast_one] at hh
  have hq : (↑(u*k%n):ℝ)+n*↑(u*k/n) = u*k := by exact_mod_cast Nat.mod_add_div (u*k) n
  have hz : ∀ a : ℤ, 1/(s:ℝ) ≤ |k*((u:ℝ)/n)-(a:ℝ)| := by
    intro a
    rcases le_or_gt a (↑(u*k/n):ℤ) with ha|ha
    · have ha' : (a:ℝ) ≤ ↑(u*k/n:ℕ) := by
        simpa only [Int.cast_natCast] using (Int.cast_le (R:=ℝ)).mpr ha
      apply le_trans _ (le_abs_self _)
      field_simp
      linarith only [hleft,congrArg (fun z : ℝ => z*s) hq,
        mul_le_mul_of_nonneg_left ha' (mul_nonneg hn'.le hp.le)]
    · have ha' : (↑(u*k/n:ℕ):ℝ)+1 ≤ (a:ℝ) := by
        simpa only [Int.cast_add,Int.cast_natCast,Int.cast_one] using
          (Int.cast_le (R:=ℝ)).mpr (show (↑(u*k/n):ℤ)+1 ≤ a by omega)
      apply le_trans _ (neg_le_abs _)
      field_simp
      linarith only [hright,congrArg (fun z : ℝ => z*s) hq,
        mul_le_mul_of_nonneg_left ha' (mul_nonneg hn'.le hp.le)]
  exact hz _

theorem Covers.real (h : Covers s v M U) (hs : 3 ≤ s) :
    ∃ y : Fin U.card → ℝ, RealCover s v M y := by
  let e := U.equivFin.symm
  refine ⟨fun i => ((e i).val:ℝ)/(↑(s^v:ℕ):ℝ),?_⟩
  intro k hk hv ha
  obtain ⟨u,hu,hdet⟩ := h k hk hv ha
  obtain ⟨i,hi⟩ := e.surjective ⟨u,hu⟩
  refine ⟨i,?_⟩
  dsimp only
  rw [hi]
  exact real_hit hs (Nat.pow_pos (by omega)) hdet

def cell (hs : 0 < s) (y : ℝ) : Fin s :=
  ⟨⌊(s:ℝ) * Int.fract y⌋₊,by
    apply (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _))).mpr
    exact mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one y)⟩

lemma cell_close {y z : ℝ} {hs : 0 < s} (he : cell hs y = cell hs z) :
    circleDist (y-z) < 1/(s:ℝ) := by
  have he' : ⌊(s:ℝ)*Int.fract y⌋₊ = ⌊(s:ℝ)*Int.fract z⌋₊ := congrArg Fin.val he
  have h₁ := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) (Int.fract_nonneg y))
  have h₂ := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) (Int.fract_nonneg z))
  have h₃ := Nat.lt_floor_add_one ((s:ℝ)*Int.fract y)
  have h₄ := Nat.lt_floor_add_one ((s:ℝ)*Int.fract z)
  rw [he'] at h₁ h₃
  have h₅ : |Int.fract y-Int.fract z| < 1/(s:ℝ) := by
    rw [lt_div_iff₀ (by positivity),← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) s),
      ← abs_mul,abs_lt]
    constructor <;> linarith only [h₁,h₂,h₃,h₄]
  apply lt_of_le_of_lt _ h₅
  rw [← close_iff]
  refine ⟨⌊y⌋-⌊z⌋,?_⟩
  rw [Int.cast_sub,show y-z-((⌊y⌋:ℝ)-(⌊z⌋:ℝ))=Int.fract y-Int.fract z by
    unfold Int.fract; ring]

lemma Free.admissible {a : ℕ} (hs : 3 ≤ s) (hi : ∀ p ∈ M, p < i ∨ i+H ≤ p)
    (ha : a < s^H) : Allowed s M (s^i*a) := by
  have hp : 0 < s := by omega
  intro p h
  rcases hi p h with hl|hu
  · rw [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left
      (Nat.pow_dvd_pow s (by omega : p+1 ≤ i)) a)]
    exact Nat.mul_pos (by omega) (Nat.pow_pos hp)
  · apply (Nat.mod_le ..).trans_lt
    exact (Nat.mul_lt_mul_of_pos_left ha (Nat.pow_pos hp)).trans_le (by
      rw [← pow_add]
      exact (Nat.pow_le_pow_right hp hu).trans (Nat.le_mul_of_pos_left _ (by omega)))

theorem gap_lower (hs : 3 ≤ s) (hg : Free v H M)
    {y : Fin d → ℝ} (h : RealCover s v M y) : H ≤ d := by
  have hp : 0 < s := by omega
  obtain ⟨j,hj,ha⟩ := hg
  let f : ℕ → Fin d → Fin s := fun a l => cell hp (↑(s^j*a:ℕ)*y l)
  have hl {a c : ℕ} (ha' : a < s^H) (hc : c < a) (he : f a = f c) : False := by
    have hh : a-c < s^H := by omega
    have hv : s^j*(a-c) < s^v := by
      apply (Nat.mul_lt_mul_of_pos_left hh (Nat.pow_pos hp)).trans_le
      rw [← pow_add]
      exact Nat.pow_le_pow_right hp hj
    obtain ⟨i,hi⟩ := h _ (Nat.mul_pos (Nat.pow_pos hp) (by omega)) hv
      (Free.admissible hs ha hh)
    have hq : s^j*c ≤ s^j*a := Nat.mul_le_mul_left _ hc.le
    rw [Nat.mul_sub,Nat.cast_sub hq,sub_mul] at hi
    exact hi.not_gt (cell_close (hs:=hp) (congrFun he i))
  have hu : (range (s^H)).card ≤ (univ : Finset (Fin d → Fin s)).card := by
    apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
    intro a ha' c hc he
    rcases lt_trichotomy a c with h₁|h₁|h₁
    · exact False.elim (hl (mem_range.mp hc) h₁ he.symm)
    · exact h₁
    exact False.elim (hl (mem_range.mp ha') h₁ he)
  rw [card_range,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hu
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < s)).mp hu

/-- A binary word of length n+1 is below twice the leading weight. -/
lemma binary_small (hs : 3 ≤ s) (h : A ⊆ range (n+1)) : ∑ i ∈ A, s^i < 2*s^n := by
  apply lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _))
  clear h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have hw : 3 * s^n ≤ s^(n+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hs
    omega

lemma binary_lt (hs : 3 ≤ s) (h : A ⊆ range v) : ∑ i ∈ A, s^i < s^v := by
  cases v with
  | zero =>
    have : A = ∅ := subset_empty.mp (by simpa using h)
    simp [this]
  | succ n =>
    apply (binary_small hs h).trans_le
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)

lemma binary_allowed (hs : 3 ≤ s) (M A : Finset ℕ) :
    Allowed s M (∑ i ∈ A, s^i) := by
  intro p _
  let C := A.filter fun i => i < p+1
  have hc : C ⊆ range (p+1) := fun _ hi => mem_range.mpr (mem_filter.mp hi).2
  have hb : s^(p+1) ∣ ∑ i ∈ A.filter (fun i => ¬i < p+1), s^i :=
    dvd_sum fun i hi => Nat.pow_dvd_pow _ (not_lt.mp (mem_filter.mp hi).2)
  obtain ⟨a,ha⟩ := hb
  rw [← sum_filter_add_sum_filter_not A (fun i => i < p+1),ha,Nat.add_mul_mod_self_left]
  exact (Nat.mod_le ..).trans_lt ((binary_small hs hc).trans_le
    (Nat.mul_le_mul_right _ (by omega)))

lemma binary_pos (hs : 3 ≤ s) (ha : A.Nonempty) : 0 < ∑ i ∈ A, s^i := by
  have hp : 0 < s := by omega
  obtain ⟨j,hj⟩ := ha
  exact (Nat.pow_pos hp).trans_le (single_le_sum (f:=fun i => s^i) (fun _ _ => Nat.zero_le _) hj)

theorem lower (hs : 3 ≤ s) (hv : 0 < v) (hg : Free v H M)
    {y : Fin d → ℝ} (h : RealCover s v M y) :
    H ≤ d ∧ v < returnConstant s s * d^2 * (Nat.log 16 d+1)^4 := by
  have hh (A : Finset ℕ) (ha : A ⊆ range v) (ha' : A.Nonempty) :=
    h _ (binary_pos hs ha') (binary_lt hs ha) (binary_allowed hs M A)
  have hd : 1 ≤ d := by
    have h₀ : {0} ⊆ range v := singleton_subset_iff.mpr (mem_range.mpr hv)
    obtain ⟨i,_⟩ := hh _ h₀ (singleton_nonempty _)
    exact Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt)
  exact ⟨gap_lower hs hg h,detector_bound hd (by omega) (by omega) y hh⟩

end
end TwoPrimeWindows.Marked
