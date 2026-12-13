module
public import TwoPrimeWindows.FactorPrefixes
public import TwoPrimeWindows.CircleCompletion

/-!
# Recognition by all integral frequencies

A uniform comparison of the circle distances of all characters
forces a single bounded integer multiplier across the whole torus.
The argument works for finite and dense images of the character group.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Dual

variable {d b : ℕ} {x y : Fin d → ℝ} {s t u v δ : ℝ} {a : ℤ}

def Dom (x y : Fin d → ℝ) (b : ℕ) : Prop :=
  ∀ k : Frequency d, circleDist (dot k y) ≤ b*circleDist (dot k x)

def Pair (x y : Fin d → ℝ) (s t : ℝ) : Prop :=
  ∃ (k : Frequency d) (m n : ℤ), s = dot k x - m ∧ t = dot k y - n

lemma dot_times (k : Frequency d) (x : Fin d → ℝ) (a : ℤ) :
    dot (fun i => a*k i) x = a*dot k x := by
  simp [dot,Int.cast_mul,mul_assoc,mul_sum]

lemma Pair.one (x y : Fin d → ℝ) : Pair x y 1 0 :=
  ⟨0,-1,0,by simp [dot],by simp [dot]⟩

lemma Pair.take (p : Pair x y s t) (q : Pair x y u v) (a : ℤ) :
    Pair x y (s-a*u) (t-a*v) := by
  obtain ⟨k,m,n,rfl,rfl⟩ := p
  obtain ⟨l,i,j,rfl,rfl⟩ := q
  exact ⟨k-(fun e => a*l e),m-a*i,n-a*j,by rw [dot_sub,dot_times]; push_cast; ring,
    by rw [dot_sub,dot_times]; push_cast; ring⟩

lemma Pair.bound (h : Dom x y b) (p : Pair x y s t) :
    circleDist t ≤ b*|s| := by
  obtain ⟨k,m,n,rfl,rfl⟩ := p
  rw [sub_eq_add_neg,← Int.cast_neg,Circle.dist_move]
  exact (h k).trans (mul_le_mul_of_nonneg_left (close_iff.mp ⟨m,le_rfl⟩) (Nat.cast_nonneg b))

lemma Pair.center (h : Dom x y b) (p : Pair x y s t) (hs : 0 < s) :
    ∃ z, Pair x y s z ∧ |z| ≤ b*s := by
  have hh := p.bound h
  rw [abs_of_pos hs] at hh
  obtain ⟨k,m,n,rfl,rfl⟩ := p
  refine ⟨_,⟨k,m,n + ⌊dot k y - n + 1/2⌋,rfl,rfl⟩,?_⟩
  rwa [Int.cast_add,← sub_sub]

/-- Use a least occupied interval of width δ. If a positive residue
below the chosen step were at least δ, subtracting it would give a
positive step in an earlier interval. -/
lemma step (x y : Fin d → ℝ) (hδ : 0 < δ) :
    ∃ s t, Pair x y s t ∧ 0 < s ∧ ∀ r z, Pair x y r z → r < s → r < δ := by
  classical
  have h : ∃ n : ℕ, ∃ s t, Pair x y s t ∧ 0 < s ∧ s < (n:ℝ)*δ := by
    obtain ⟨n,hn⟩ := exists_nat_gt (1/δ)
    exact ⟨n,1,0,Pair.one x y,zero_lt_one,(div_lt_iff₀ hδ).mp hn⟩
  obtain ⟨s,t,p,hs,hb⟩ := Nat.find_spec h
  refine ⟨s,t,p,hs,fun r z pr hr => ?_⟩
  by_contra! he
  have hn : 0 < Nat.find h := by
    have hp : (0:ℝ) < Nat.find h := pos_of_mul_pos_left (hs.trans hb) hδ.le
    exact_mod_cast hp
  apply Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega)
  have hp := p.take pr 1
  simp only [Int.cast_one,one_mul] at hp
  refine ⟨_,_,hp,sub_pos.mpr hr,?_⟩
  rw [Nat.cast_sub hn,Nat.cast_one,sub_mul,one_mul]
  linarith only [hb,he]

structure Step (x y : Fin d → ℝ) (b : ℕ) (δ s t : ℝ) : Prop where
  pair : Pair x y s t
  pos : 0 < s
  small : |t| ≤ b*s
  gap : ∀ r z, Pair x y r z → r < s → r < δ

lemma Step.quotient (w : Step x y b δ s t) (h : Dom x y b)
    (p : Pair x y u v) (hu : 0 ≤ u) :
    ∃ m : ℤ, 0 ≤ (m:ℝ) ∧ 0 ≤ u-m*s ∧ u-m*s < δ ∧ Close (b*(u-m*s)) (v-m*t) := by
  let m := ⌊u/s⌋
  have hlo : (m:ℝ)*s ≤ u := (le_div_iff₀ w.pos).mp (Int.floor_le _)
  have hhi : u < ((m:ℝ)+1)*s := (div_lt_iff₀ w.pos).mp (Int.lt_floor_add_one _)
  have he := p.take w.pair m
  refine ⟨m,?_,sub_nonneg.mpr hlo,w.gap _ _ he (by linarith),?_⟩
  · exact_mod_cast Int.floor_nonneg.mpr (div_nonneg hu w.pos.le)
  · rw [close_iff]
    simpa only [abs_of_nonneg (sub_nonneg.mpr hlo)] using he.bound h

lemma Step.slope (w : Step x y b δ s t) (h : Dom x y b) :
    ∃ a : ℤ, |(a:ℝ)| ≤ b ∧ |t-a*s| ≤ 2*b*δ*s := by
  obtain ⟨m,hm,hl,hr,z,hz⟩ := w.quotient h (Pair.one x y) zero_le_one
  refine ⟨-z,?_,?_⟩
  · rw [Int.cast_neg,abs_neg]
    have he := abs_sub_le (0:ℝ) (0-(m:ℝ)*t) (z:ℝ)
    simp only [zero_sub,neg_neg,abs_neg,abs_mul,abs_of_nonneg hm] at he hz
    linarith only [he,hz,mul_le_mul_of_nonneg_left w.small hm]
  · rw [Int.cast_neg,show t- -(z:ℝ)*s = (1-(m:ℝ)*s)*t - s*(0-(m:ℝ)*t-z) by ring]
    apply (abs_sub ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hl,abs_of_pos w.pos]
    linarith only [mul_le_mul_of_nonneg_left w.small hl,
      mul_le_mul_of_nonneg_left hz w.pos.le,
      mul_le_mul_of_nonneg_left hr.le (mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) w.pos.le)]

lemma Step.action (w : Step x y b δ s t) (h : Dom x y b) (hδ : 0 < δ)
    (ha : |(a:ℝ)| ≤ b) (ht : |t-a*s| ≤ 2*b*δ*s) (p : Pair x y u v)
    (hu : 0 ≤ u) (hu' : u ≤ 1) : Close (4*b*δ) (v-a*u) := by
  obtain ⟨m,hm,hl,hr,z,hz⟩ := w.quotient h p hu
  refine ⟨z,?_⟩
  rw [show v-a*u-z = (v-m*t-z) + m*(t-a*s) - a*(u-m*s) by ring]
  apply (abs_sub ..).trans
  apply (add_le_add_left (abs_add_le ..) _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hm,abs_of_nonneg hl]
  have hb := Nat.cast_nonneg (α:=ℝ) b
  linarith only [hz,mul_le_mul_of_nonneg_left ht hm,mul_le_mul_of_nonneg_right ha hl,
    mul_le_mul_of_nonneg_left hr.le hb,
    mul_le_mul_of_nonneg_left ((sub_nonneg.mp hl).trans hu') (mul_nonneg hb hδ.le)]

lemma approx (h : Dom x y b) (hδ : 0 < δ) :
    ∃ a : ℤ, |(a:ℝ)| ≤ b ∧ ∀ k, circleDist (dot k y - a*dot k x) ≤ 4*b*δ := by
  obtain ⟨s,t,p,hs,hg⟩ := step x y hδ
  obtain ⟨z,hp,hz⟩ := p.center h hs
  have w : Step x y b δ s z := ⟨hp,hs,hz,hg⟩
  obtain ⟨a,ha,ht⟩ := w.slope h
  refine ⟨a,ha,fun k => ?_⟩
  have he : Pair x y (dot k x - ⌊dot k x⌋) (dot k y) := ⟨k,⌊dot k x⌋,0,rfl,by simp⟩
  have hh := close_iff.mp (w.action h hδ ha ht he (sub_nonneg.mpr (Int.floor_le _))
    (by linarith only [Int.lt_floor_add_one (dot k x)]))
  rw [show dot k y - a*(dot k x - ⌊dot k x⌋) =
    dot k y - a*dot k x + ↑(a * ⌊dot k x⌋) by push_cast; ring,Circle.dist_move] at hh
  exact hh

def Multiple (x y : Fin d → ℝ) (b : ℕ) : Prop :=
  ∃ a : ℤ, |(a:ℝ)| ≤ b ∧ ∀ i, ∃ z : ℤ, y i = a*x i + z

lemma dot_coord (i : Fin d) (x : Fin d → ℝ) :
    dot (fun j => if i=j then 1 else 0) x = x i := by
  simp [dot,ite_mul]

lemma obstruction (h : ¬Multiple x y b) (U : Finset ℤ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ U, |(a:ℝ)| ≤ b →
      ∃ i, ε ≤ circleDist (y i - a*x i) := by
  induction U using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert a U _ ih =>
    obtain ⟨ε,hε,hu⟩ := ih
    by_cases ha : |(a:ℝ)| ≤ b
    · have hg : ∃ i, 0 < circleDist (y i - a*x i) := by
        by_contra! hn
        refine h ⟨a,ha,fun i => ?_⟩
        obtain ⟨z,hz⟩ := close_iff.mpr (hn i)
        exact ⟨z,by linarith only [abs_nonpos_iff.mp hz]⟩
      obtain ⟨i,hi⟩ := hg
      refine ⟨min ε (circleDist (y i - a*x i)),lt_min hε hi,fun c hc hcb => ?_⟩
      rcases mem_insert.mp hc with rfl|hc
      · exact ⟨i,min_le_right ..⟩
      obtain ⟨j,hj⟩ := hu c hc hcb
      exact ⟨j,(min_le_left ..).trans hj⟩
    refine ⟨ε,hε,fun c hc hcb => hu c ((mem_insert.mp hc).resolve_left ?_) hcb⟩
    exact fun e => ha (e ▸ hcb)

theorem classification : Dom x y b ↔ Multiple x y b := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨ε,hε,hu⟩ := obstruction hn (Icc (-(b:ℤ)) (b:ℤ))
    let δ := ε / (4*(b:ℝ)+1)
    have hδ : 0 < δ := by unfold δ; positivity
    obtain ⟨a,ha,hf⟩ := approx h hδ
    have ha' : |a| ≤ (b:ℤ) := by exact_mod_cast ha
    obtain ⟨i,hi⟩ := hu a (mem_Icc.mpr (abs_le.mp ha')) ha
    have he := hf (fun j => if i=j then 1 else 0)
    rw [dot_coord,dot_coord] at he
    have ht : δ*(4*(b:ℝ)+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [hδ,ht,he,hi]
  · rintro ⟨a,ha,h⟩ k
    choose z hz using h
    have hh : dot k y = a*dot k x + ↑(∑ i, k i*z i) := by
      rw [show y = (fun i => (a:ℝ)*x i + (z i:ℝ)) from funext hz]
      simp only [dot,mul_add,sum_add_distrib,Int.cast_sum,Int.cast_mul,mul_sum]
      exact congrArg (· + ∑ i, (k i:ℝ)*(z i:ℝ)) (sum_congr rfl fun i _ => by ring)
    rw [hh,Circle.dist_move]
    exact (circleDist_int ..).trans (mul_le_mul_of_nonneg_right ha (circleDist_nonneg _))

theorem between_iff {X Y : ℕ → Fin d → ℝ} :
    Between X Y b ↔ ∀ j, Multiple (X j) (Y j) b ∧ Multiple (Y j) (X (j+1)) b := by
  simp only [← classification]
  exact ⟨fun h j => ⟨fun k => h.left k j,fun k => h.right k j⟩,
    fun h => ⟨fun k j => (h j).1 k,fun k j => (h j).2 k⟩⟩

/-- A relation between two successive factors always gives a bounded
integer annihilating the starting point, coordinate by coordinate. -/
lemma annihilator {X Y : ℕ → Fin d → ℝ} {j : ℕ} {f g : ℤ}
    (o : Orbit X b) (hf : |(f:ℝ)| ≤ b) (hg : |(g:ℝ)| ≤ b)
    (h : ∀ i, ∃ m : ℤ, Y j i = f*X j i + m)
    (h' : ∀ i, ∃ n : ℤ, X (j+1) i = g*Y j i + n) :
    |((o.scale j:ℤ) - g*f : ℤ)| ≤ (b:ℤ)*((b:ℤ)+1) ∧
      ∀ i, ∃ m : ℤ, (↑((o.scale j:ℤ)-g*f):ℝ)*X j i = m := by
  constructor
  · have he := mul_le_mul hg hf (abs_nonneg _) (Nat.cast_nonneg b)
    have hh : |(o.scale j:ℝ) - g*f| ≤ (b:ℝ)*(b+1) := by
      apply (abs_sub ..).trans
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      linarith only [he,(o.scale_bounds j).2]
    exact_mod_cast hh
  intro i
  obtain ⟨m,hm⟩ := h i
  obtain ⟨n,hn⟩ := h' i
  rw [o.step,hm] at hn
  exact ⟨g*m+n,by push_cast; linarith only [hn]⟩

/-- Away from bounded torsion the two integers multiply exactly. -/
theorem exact_split {X Y : ℕ → Fin d → ℝ} {j : ℕ} (o : Orbit X b)
    (h : Between X Y b)
    (ht : ∀ n : ℤ, |n| ≤ (b:ℤ)*((b:ℤ)+1) →
      (∀ i, ∃ m : ℤ, (n:ℝ)*X j i = m) → n = 0) :
    ∃ f g : ℤ, |(f:ℝ)| ≤ b ∧ |(g:ℝ)| ≤ b ∧ g*f = (o.scale j:ℤ) ∧
      (∀ i, ∃ m : ℤ, Y j i = f*X j i + m) ∧
      (∀ i, ∃ n : ℤ, X (j+1) i = g*Y j i + n) := by
  obtain ⟨⟨f,hf,he⟩,⟨g,hg,hh⟩⟩ := between_iff.mp h j
  have hx := annihilator o hf hg he hh
  exact ⟨f,g,hf,hg,(sub_eq_zero.mp (ht _ hx.1 hx.2)).symm,he,hh⟩

end Factor.Dual

end
end TwoPrimeWindows.Returns
