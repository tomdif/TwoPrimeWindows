module
public import TwoPrimeWindows.FactorDual
public import TwoPrimeWindows.FactorMasks

/-!
# Lower and upper weights for unknown intermediate points

Below the first threshold the next integer multiple cannot decrease
the distance. Below both thresholds a modular factorization becomes
an exact one, which also controls the largest possible distance.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

open Circle

variable {b j n : ℕ} {x y : ℕ → Fin 1 → ℝ} {f : ℤ} {z : ℝ}

lemma int_one (hf : f ≠ 0) : (1:ℝ) ≤ |(f:ℝ)| := by
  exact_mod_cast (show (1:ℤ) ≤ |f| by have := abs_pos.mpr hf; omega)

lemma no_wrap (h : |(f:ℝ)| * circleDist z + circleDist (f*z) < 1) :
    circleDist (f*z) = |(f:ℝ)| * circleDist z := by
  let m : ℤ := ⌊(f:ℝ)*z+1/2⌋ - f*⌊z+1/2⌋
  have he : (m:ℝ) = f*lift z - lift (f*z) := by
    unfold m lift
    push_cast
    ring
  have hm : m = 0 := by
    by_contra hn
    have hh := int_one hn
    rw [he] at hh
    have hu := hh.trans (abs_sub ..)
    rw [abs_mul] at hu
    exact h.not_ge hu
  rw [hm,Int.cast_zero,eq_comm,sub_eq_zero] at he
  rw [circleDist,circleDist,← he,abs_mul]

lemma no_torsion (h : |(f:ℝ)| * circleDist z < 1) (hz : 0 < circleDist z)
    (hm : ∃ m : ℤ, (f:ℝ)*z = m) : f = 0 := by
  have ht : circleDist (f*z) = 0 := by
    obtain ⟨m,hm⟩ := hm
    rw [hm,← zero_add (m:ℝ),dist_move,circleDist_zero]
  have he := no_wrap (f:=f) (z:=z) (by rw [ht,add_zero]; exact h)
  by_contra hn
  exact (mul_pos (zero_lt_one.trans_le (int_one hn)) hz).ne (ht.symm.trans he)

def unitScale (b : ℕ) : ℝ := b*((b:ℝ)+1)

def weight (x : ℕ → Fin 1 → ℝ) (b j : ℕ) :=
  max (((b:ℝ)+1)*t x (j+1)) (unitScale b * min (t x j) (1-b*t x j))

variable (o : Orbit x b)

include o in
lemma base_pos : (2:ℝ) ≤ b := (o.scale_bounds 0).1.trans (o.scale_bounds 0).2

include o in
lemma next_le (j : ℕ) : t x (j+1) ≤ (o.scale j:ℝ)*t x j := by
  rw [t,t,o.step]
  exact natural_multiple le_rfl _

include o in
lemma next_bound (j : ℕ) : t x (j+1) ≤ b*t x j :=
  (next_le o j).trans (mul_le_mul_of_nonneg_right (o.scale_bounds j).2 (nonneg x j))

lemma weight_next (_o : Orbit x b) (j : ℕ) : ((b:ℝ)+1)*t x (j+1) ≤ weight x b j := by
  exact le_max_left ..

include o in
lemma small_weight (hj : ((b:ℝ)+1)*t x j < 1) :
    weight x b j = unitScale b*t x j := by
  rw [weight,min_eq_left (by linarith only [hj]),max_eq_right]
  unfold unitScale
  linarith only [mul_le_mul_of_nonneg_left (next_bound o j) (by positivity : 0 ≤ (b:ℝ)+1)]

include o in
lemma local_eq (hj : j ≠ 0) (h : weight x b (j-1) < 1) :
    weight x b j = unitScale b*t x j := by
  have hh := lt_of_le_of_lt (weight_next o (j-1)) h
  rw [Nat.sub_add_cancel (show 1 ≤ j by omega)] at hh
  exact small_weight o hh

include o in
lemma small_step (hz : unitScale b*t x j < 1) :
    t x (j+1) = (o.scale j:ℝ)*t x j ∧ ((b:ℝ)+1)*t x (j+1) < 1 := by
  have hb := base_pos o
  have hs : (b:ℝ)*t x j + t x (j+1) < 1 ∧ ((b:ℝ)+1)*t x (j+1) < 1 := by
    unfold unitScale at hz
    have hn := nonneg x j
    constructor
    · linarith only [hz,next_bound o j,
        mul_le_mul_of_nonneg_right hb (mul_nonneg (Nat.cast_nonneg b) hn),hn]
    linarith only [hz,mul_le_mul_of_nonneg_left (next_bound o j) (by positivity : 0 ≤ (b:ℝ)+1)]
  refine ⟨?_,hs.2⟩
  have hp : (o.scale j:ℝ)*t x j + t x (j+1) < 1 :=
    lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_right (o.scale_bounds j).2
      (nonneg x j)) _) hs.1
  rw [t,t,o.step] at hp ⊢
  have he := no_wrap (f:=(o.scale j:ℤ)) (z:=x j 0) (by
    rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]; exact hp)
  rwa [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)] at he

def weights (o : Orbit x b) : Weights b where
  value := weight x b
  a := o.scale
  lo := o.lo
  hi := o.hi
  nonneg := by
    intro j
    exact le_trans (mul_nonneg (by positivity) (nonneg x (j+1))) (weight_next o j)
  step := by
    intro j hj hp hw
    rw [local_eq o hj hp] at hw ⊢
    obtain ⟨he,hl⟩ := small_step o hw
    rw [small_weight o hl,he]
    ring

lemma left_le (h : Between x y b) (j : ℕ) : t y j ≤ b*t x j := by
  have hh := h.left 1 j
  rwa [dot_one,dot_one] at hh

lemma right_le (h : Between x y b) (j : ℕ) : t x (j+1) ≤ b*t y j := by
  have hh := h.right 1 j
  rwa [dot_one,dot_one] at hh

include o in
lemma lower_min (h : Between x y b) (j : ℕ) :
    min (t x j) (1-b*t x j) ≤ t y j := by
  by_contra! he'
  obtain ⟨he,hj⟩ := lt_min_iff.mp he'
  have hx : 0 < t x j := (nonneg y j).trans_lt he
  obtain ⟨f,hf,hy⟩ := (Dual.between_iff.mp h j).1
  obtain ⟨m,hm⟩ := hy 0
  have hy' : t y j = circleDist (f*x j 0) := by rw [t,hm,dist_move]
  have hn : f ≠ 0 := by
    intro h0
    have hs := right_le h j
    rw [hy',h0,Int.cast_zero,zero_mul,circleDist_zero,mul_zero] at hs
    have h₁ := mul_le_mul_of_nonneg_right (o.scale_bounds j).2 hx.le
    have h₂ : circleDist (↑(o.scale j:ℤ)*x j 0) ≤ 0 := by
      rw [Int.cast_natCast,← o.step]
      exact hs
    have h₃ := no_torsion (f:=(o.scale j:ℤ)) (z:=x j 0) (by
      rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
      change (o.scale j:ℝ)*t x j < 1
      linarith only [h₁,hj,nonneg y j]) hx (by
        obtain ⟨k,hk⟩ := close_iff.mpr h₂
        exact ⟨k,sub_eq_zero.mp (abs_nonpos_iff.mp hk)⟩)
    have := o.lo j
    omega
  have h₁ : |(f:ℝ)| * t x j + t y j < 1 := by
    linarith only [he,hj,mul_le_mul_of_nonneg_right hf hx.le]
  rw [hy'] at h₁ he
  rw [no_wrap h₁] at he
  exact he.not_ge (le_mul_of_one_le_left hx.le (int_one hn))

include o in
lemma nondecrease (h : Between x y b) (hj : ((b:ℝ)+1)*t x j < 1) :
    t x j ≤ t y j := by
  rw [← min_eq_left (show t x j ≤ 1-b*t x j by linarith only [hj])]
  exact lower_min o h _

include o in
lemma lower (h : Between x y b) (j : ℕ) :
    (weights o).value j ≤ unitScale b*t y j := by
  change weight x b j ≤ _
  apply max_le
  · unfold unitScale
    linarith only [mul_le_mul_of_nonneg_left (right_le h j) (by positivity : 0 ≤ (b:ℝ)+1)]
  exact mul_le_mul_of_nonneg_left (lower_min o h j) (by unfold unitScale; positivity)

include o in
lemma sharp_step (h : Between x y b) (hj : unitScale b*t x j < 1) :
    t y j ≤ t x (j+1) := by
  rcases (nonneg x j).eq_or_lt with he|he
  · exact (left_le h j).trans (by rw [← he,mul_zero]; exact nonneg x _)
  have ht (n : ℤ) (hn : |n| ≤ (b:ℤ)*((b:ℤ)+1))
      (ha : ∀ i, ∃ m : ℤ, (n:ℝ)*x j i = m) : n = 0 :=
    no_torsion (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (show |(n:ℝ)| ≤ unitScale b by unfold unitScale; exact_mod_cast hn) he.le) hj) he (ha 0)
  obtain ⟨f,g,_,_,hfg,hf,_⟩ := Dual.exact_split o h ht
  obtain ⟨m,hm⟩ := hf 0
  have hn : g ≠ 0 := by
    intro hg
    rw [hg,zero_mul] at hfg
    have := o.lo j
    omega
  have hs : |(f:ℝ)| ≤ o.scale j := by
    apply (le_mul_of_one_le_left (abs_nonneg _) (int_one hn)).trans
    rw [← abs_mul,← Int.cast_mul,hfg,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
  rw [(small_step o hj).1,t,hm,dist_move]
  exact (circleDist_int ..).trans (mul_le_mul_of_nonneg_right hs he.le)

lemma upper (h : Between x y b) (hj : (weights o).clean j) :
    unitScale b*t y j ≤ (weights o).nextWeight j := by
  have hp : weight x b j < 1 := hj.2.2
  have hz := hp
  rw [local_eq o hj.1 hj.2.1] at hz
  change _ ≤ weight x b (j+1)
  rw [local_eq o (Nat.succ_ne_zero _) (by simpa using hp)]
  exact mul_le_mul_of_nonneg_left (sharp_step o h hz) (by unfold unitScale; positivity)

/-- All but possibly a consecutive mark can be charged at the smaller
scale. The factor is bounded below even when b is small. -/
def discount (b : ℕ) := ((b:ℝ)^2+1) / unitScale b

lemma scale_pos (hb : 5 ≤ b) : 0 < unitScale b := by
  have : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  unfold unitScale
  positivity

lemma discount_le (hb : 5 ≤ b) : discount b ≤ 1 := by
  rw [discount,div_le_one (scale_pos hb),unitScale]
  linarith only [show (5:ℝ) ≤ b by exact_mod_cast hb]

lemma discount_lo (hb : 5 ≤ b) : 2/3 ≤ discount b := by
  rw [discount,le_div_iff₀ (scale_pos hb),unitScale]
  nlinarith only [show (5:ℝ) ≤ b by exact_mod_cast hb]

lemma discount_mul (hb : 5 ≤ b) :
    discount b * unitScale b = (b:ℝ)^2+1 := div_mul_cancel₀ _ (scale_pos hb).ne'

include o in
lemma next_lower (j : ℕ) : weight x b j ≤ unitScale b*t x (j+1) := by
  let y : ℕ → Fin 1 → ℝ := fun j i => (o.scale j:ℝ)*x j i
  have h : Between x y b := split o o.scale (fun _ => 1) (fun _ => mul_one _)
  have ht : t y j = t x (j+1) := by rw [t,t,o.step]
  rw [← ht]
  exact lower o h _

lemma isolated (hb : 5 ≤ b) (hm : 1 ≤ (weights o).value j)
    (hn : (weights o).value (j+1) < 1) : 1 ≤ discount b*(weights o).value j := by
  change 1 ≤ weight x b j at hm
  change weight x b (j+1) < 1 at hn
  change _ ≤ _*weight x b j
  have hu := lt_of_le_of_lt (le_max_right _ _) hn
  have ht : unitScale b*(1-b*t x (j+1)) < 1 := by
    rw [mul_min_of_nonneg _ _ (scale_pos hb).le] at hu
    exact (min_lt_iff.mp hu).resolve_left (not_lt.mpr (hm.trans (next_lower o j)))
  have hw := mul_le_mul_of_nonneg_left (weight_next o j) (sq_nonneg (b:ℝ))
  rw [discount,div_mul_eq_mul_div,le_div_iff₀ (scale_pos hb)]
  unfold unitScale at ht ⊢
  linarith only [ht,hw,hm]

end Factor.Scalar

end
end TwoPrimeWindows.Returns
