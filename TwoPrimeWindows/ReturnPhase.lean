module
public import TwoPrimeWindows.ReturnTorus
public import TwoPrimeWindows.ReturnSpectrum

/-!
# Centered lifts and signed approximations

We keep coordinates in the reals and measure discrepancies modulo
one. A difference of two subset sums is convenient for summation.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section
variable {d : ℕ} {δ η y z : ℝ} {A B V : Finset ℕ}
    {j : ℕ} {x : ℕ → Fin d → ℝ}

def lift (y : ℝ) := y - (⌊y+1/2⌋:ℝ)
def circleDist (y : ℝ) := |lift y|

lemma lift_bounds (y : ℝ) : -(1/2) ≤ lift y ∧ lift y < 1/2 := by
  unfold lift
  constructor <;> linarith only [Int.floor_le (y+1/2),Int.lt_floor_add_one (y+1/2)]

lemma circleDist_max (y : ℝ) : circleDist y ≤ 1/2 :=
  abs_le.mpr ⟨(lift_bounds y).1,(lift_bounds y).2.le⟩

lemma circleDist_nonneg (y : ℝ) : 0 ≤ circleDist y := abs_nonneg _

lemma lift_unique (a : ℤ) (hl : -(1/2) ≤ y-(a:ℝ)) (hh : y-(a:ℝ) < 1/2) :
    lift y = y-(a:ℝ) := by
  have he : ⌊y+1/2⌋=a := Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
  rw [lift,he]

lemma close_iff : Close δ y ↔ circleDist y ≤ δ := by
  constructor
  · rintro ⟨a,h⟩
    rcases lt_or_ge δ (1/2) with hd|hd
    · have hx := abs_lt.mp (h.trans_lt hd)
      rw [circleDist,lift_unique a hx.1.le hx.2]
      exact h
    · exact (circleDist_max y).trans hd
  · exact fun h => ⟨⌊y+1/2⌋,h⟩

lemma Close.sub (hy : Close δ y) (hz : Close η z) : Close (δ+η) (y-z) := by
  obtain ⟨a,ha⟩ := hy
  obtain ⟨b,hb⟩ := hz
  refine ⟨a-b,?_⟩
  rw [Int.cast_sub,show y-z-((a:ℝ)-b) = (y-a)-(z-b) by ring]
  exact (abs_sub ..).trans (add_le_add ha hb)

lemma Close.smul (hy : Close δ y) {a : ℤ} (ha : |(a:ℝ)| ≤ η) :
    Close (η*δ) (a*y) := by
  obtain ⟨b,hb⟩ := hy
  refine ⟨a*b,?_⟩
  rw [Int.cast_mul,← mul_sub,abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

lemma Close.sum {β : Type*} {F : Finset β} {y : β → ℝ} (h : ∀ i ∈ F, Close δ (y i)) :
    Close (F.card*δ) (∑ i ∈ F, y i) := by
  classical
  have hex (i : β) : ∃ a : ℤ, i ∈ F → |y i-(a:ℝ)| ≤ δ := by
    by_cases hi : i ∈ F
    · obtain ⟨a,ha⟩ := h i hi
      exact ⟨a,fun _ => ha⟩
    exact ⟨0,by simp [hi]⟩
  choose a ha using hex
  refine ⟨∑ i ∈ F, a i,?_⟩
  rw [Int.cast_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum ha

abbrev Frequency (d : ℕ) := Fin d → ℤ

def dot (k : Frequency d) (y : Fin d → ℝ) : ℝ := ∑ i, (k i:ℝ)*y i

lemma dot_sub (k l : Frequency d) (y : Fin d → ℝ) :
    dot (k-l) y = dot k y-dot l y := by
  simp [dot,sub_mul,sum_sub_distrib]

lemma dot_sum (k : Frequency d) (x : ℕ → Fin d → ℝ) (A : Finset ℕ) :
    dot k (pointSum x A) = ∑ j ∈ A, dot k (x j) := by
  simp only [dot,pointSum,mul_sum]
  exact sum_comm

lemma dot_combo (k : Frequency d) (x : ℕ → Fin d → ℝ) (j : ℕ) (A B : Finset ℕ) :
    dot k (fun i => x j i + pointSum x A i - pointSum x B i) =
    dot k (x j) + (∑ i ∈ A, dot k (x i)) - (∑ i ∈ B, dot k (x i)) := by
  rw [← dot_sum,← dot_sum]
  simp only [dot,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]

lemma dot_distance_sub (k l : Frequency d) (y : Fin d → ℝ) :
    circleDist (dot (k-l) y) ≤ |lift (dot k y)-lift (dot l y)| := by
  rw [dot_sub,← close_iff]
  refine ⟨⌊dot k y+1/2⌋-⌊dot l y+1/2⌋,?_⟩
  rw [Int.cast_sub]
  unfold lift
  exact le_of_eq (congrArg abs (by ring))

lemma Approx.project (hp : Approx x δ A j) {v : ℕ} (ha : A.card ≤ v)
    {k : Frequency d} {B : ℝ} (hb : ∀ i, |(k i:ℝ)| ≤ B) (he : 0 ≤ η)
    (h : ∀ a ∈ A, circleDist (dot k (x a)) ≤ η) :
    circleDist (dot k (x j)) ≤ 2*v*η+B*d*δ := by
  obtain ⟨S,hs,T,ht,hp⟩ := hp
  have hmain : Close ((univ : Finset (Fin d)).card*(B*δ))
      (dot k (fun i => x j i + pointSum x S i - pointSum x T i)) :=
    Close.sum fun i _ => (hp i).smul (hb i)
  rw [dot_combo,card_univ,Fintype.card_fin] at hmain
  have hw (W : Finset ℕ) (hw : W ⊆ A) : Close (v*η) (∑ a ∈ W, dot k (x a)) := by
    apply close_iff.mpr
    apply le_trans (close_iff.mp (Close.sum (F:=W)
      (y:=fun a => dot k (x a)) (fun a hh => close_iff.mpr (h a (hw hh)))))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card hw).trans ha) he
  have hfinal := hmain.sub ((hw S hs).sub (hw T ht))
  rw [show (d:ℝ)*(B*δ)+(v*η+v*η) = 2*v*η+B*d*δ by ring,
    show dot k (x j)+(∑ a ∈ S, dot k (x a))-(∑ a ∈ T, dot k (x a))-
      ((∑ a ∈ S, dot k (x a))-(∑ a ∈ T, dot k (x a))) = dot k (x j) by ring] at hfinal
  exact close_iff.mp hfinal

end
end TwoPrimeWindows.Returns
