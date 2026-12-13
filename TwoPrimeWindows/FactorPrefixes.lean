module
public import TwoPrimeWindows.FactorScale
public import TwoPrimeWindows.FactorSelection
public import TwoPrimeWindows.ReturnPrefixes

/-!
# One choice before all integral splittings of every step

Both the positions and their free subsets are independent of the
intermediate points. The result includes counts of successful settings
for every permitted shift and every target on the free positions.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor

open Scale

variable {d b s r D B N : ℕ} {x : ℕ → Fin d → ℝ} {K : Kernel d}
    {p : Budget} {P J U A C : Finset ℕ}

lemma all_inputs (f : Fits s d (limit b) D B) (o : Orbit x b) (hs : K.Supported B)
    (hl : K.Localized D r) (N : ℕ) :
    ∃ W, ∀ m ≤ N, (wide s d (limit b) D B).Work x (test K x b) m W := by
  let p := wide s d (limit b) D B
  have h : p.Valid d (limit b) := f.wide_valid
  have hc := f.capacity
  have hb : 1 ≤ b := le_trans (by decide : 1 ≤ 2) ((o.lo 0).trans (o.hi 0))
  have hb' : (b:ℝ) ≤ limit b := by exact_mod_cast limit_le b
  have hsmall : 2*(b:ℝ)*(1/(X s:ℝ)^32) < 1 := by
    apply lt_of_le_of_lt _ hc.small
    gcongr
  have htail : 16*(1/(X s:ℝ)^32)*(1+(b:ℝ)^2*↑(X s^22:ℕ)) ≤ 1/256 := by
    apply le_trans _ hc.tail
    gcongr
  obtain ⟨W,hw,hh⟩ := (nextOrbit o).capture_all (K.models hs _) h.sparse.binary
    hc.pos h.sparse.bcap hc.phase hsmall htail N
  have hv : 2*b*(1+2*p.bound d) ≤ p.v := by
    apply le_trans _ (room f hb)
    have : p.bound d ≤ p.correctionCost d (limit b) := Nat.le_add_right ..
    exact Nat.mul_le_mul (Nat.mul_le_mul_right b (by decide))
      (show 1+2*p.bound d ≤ 1+4*p.correctionCost d (limit b) by omega)
  exact ⟨W,fun m hm => work h o hs hl (hh m hm)
    ((Nat.add_le_add_right hw _).trans hc.alphabet) (budget_energy f hb) (extra ..) hv⟩

/-- An explicit bound uniform in the splitting and every prefix length. -/
def bound (b r d : ℕ) := 8*correctionBound (limit b) r d+1

theorem prefix_controls (hd : 1 ≤ d) (hr : 1 ≤ r) (o : Orbit x b) :
    ∃ P : Finset ℕ, P.card ≤ bound b r d ∧
      ∀ v : ℕ, ∃ J ⊆ range v ∩ P,
        Controls x b r (returnDepth r d) J (range v \ P) := by
  let D := returnDepth r d
  let B := Trig.width r D
  let K := Trig.tensor d B r hr
  let s := Scale.index (limit b) r d
  have he : 4*r ≤ 2^(exponent r) := Nat.le_pow_clog (by decide) _
  have hb : 1 ≤ b := le_trans (by decide : 1 ≤ 2) ((o.lo 0).trans (o.hi 0))
  have hp : 0 < 16*r^4 := Nat.mul_pos (by decide) (Nat.pow_pos hr)
  have fit : Fits s d (limit b) D B :=
    ⟨Scale.index_large ..,hd,hb.trans (limit_le b),
      Nat.le_mul_of_pos_left _ (by omega : 0 < exponent r + 6),
      Nat.le_mul_of_pos_left _ hp,Scale.index_room ..⟩
  have hl : K.Localized D r := Trig.tensor_localized hd hr he
  have hs : K.Supported B := Trig.tensor_supported d B hr
  have small (v : ℕ) : ∃ P : Finset ℕ, P.card ≤ bound b r d ∧
      ∀ m ≤ v, ∃ J ⊆ range m ∩ P, Controls x b r D J (range m \ P) := by
    obtain ⟨W,hc⟩ := all_inputs fit o hs hl v
    obtain ⟨P,ht,hj⟩ := choose_prefixes fit.wide_valid o hs hl hc (extra ..) (room fit hb)
    exact ⟨P,ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (fit.correction_bound.trans
      (Nat.mul_le_mul_left _ (Scale.length_le _ _ hd)))) _),hj⟩
  choose S ht hs' using small
  obtain ⟨P,hp,hh⟩ := frequent_restrictions ht
  refine ⟨P,hp,fun v => ?_⟩
  obtain ⟨m,hm,he⟩ := hh v
  have he' : range v \ P = range v \ S m := by
    rw [show range v \ P = range v \ (range v ∩ P) by ext; simp,
      ← he,show range v \ (range v ∩ S m) = range v \ S m by ext; simp]
  rw [← he,he']
  exact hs' m v hm

lemma Controls.exists (h : Controls x b r D J U) {y : ℕ → Fin d → ℝ}
    (hy : Between x y b) {z : Fin d → ℝ}
    (hz : ∀ k, circleDist (dot k z) ≤ b*variation x U k) (hc : C ⊆ J) :
    ∃ B ⊆ J, ∀ i, circleDist (z i + pointSum y B i - pointSum y C i) < 1/(r:ℝ) := by
  have ht := h y hy z hz C hc
  obtain ⟨B,hB⟩ := card_pos.mp (show 0 < (matchesAt y r J (z-pointSum y C)).card by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,mul_zero] at ht
    exact Nat.not_lt_zero _ ht)
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hB
  refine ⟨B,mem_powerset.mp h₁,fun i => ?_⟩
  have := h₂ i
  simp only [Pi.sub_apply] at this
  rwa [show z i + pointSum y B i - pointSum y C i =
    z i - pointSum y C i + pointSum y B i by ring]

lemma Controls.fixed (h : Controls x b r D J U) {y : ℕ → Fin d → ℝ}
    (hy : Between x y b) : TwoPrimeWindows.Returns.Controls y 1 r D J U := by
  intro z hz
  refine h y hy z (fun k => (hz k).trans ?_)
  rw [Nat.cast_one,one_mul]
  unfold variation
  rw [mul_sum]
  exact sum_le_sum fun j _ => hy.left k j

/-- The same correction positions work for every prefix and every
choice of intermediate points, including integral factors. -/
theorem prefix_completion (hd : 1 ≤ d) (hr : 1 ≤ r) (o : Orbit x b) :
    ∃ P : Finset ℕ, P.card ≤ bound b r d ∧
      ∀ y, Between x y b → ∀ v, Completes y r (range v) (range v ∩ P) := by
  obtain ⟨P,hp,hh⟩ := prefix_controls hd hr o
  refine ⟨P,hp,fun y hy v => ?_⟩
  obtain ⟨J,hj,h⟩ := hh v
  rw [show range v \ P = range v \ (range v ∩ P) by ext; simp] at h
  exact (h.fixed hy).completes le_rfl hj

lemma natural_multiple {u b : ℕ} (h : u ≤ b) (w : ℝ) :
    circleDist ((u:ℝ)*w) ≤ b*circleDist w := by
  have he := (close_iff.mpr (le_refl (circleDist w))).smul
    (a:=(u:ℤ)) (η:=(b:ℝ)) (by rw [Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) u)]; exact_mod_cast h)
  rw [Int.cast_natCast] at he
  exact close_iff.mp he

lemma phase_mul (u : ℕ) (k : Frequency d) (w : Fin d → ℝ) :
    dot k (fun i => (u:ℝ)*w i) = (u:ℝ)*dot k w := by
  unfold dot
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma split (o : Orbit x b) (f g : ℕ → ℕ) (h : ∀ j, f j*g j = o.scale j) :
    Between x (fun j i => (f j:ℝ)*x j i) b := by
  have pos (j : ℕ) : 0 < f j ∧ 0 < g j :=
    by
      have h' : 0 < f j*g j := by rw [h]; have := o.lo j; omega
      constructor <;> by_contra! hz <;> simp [Nat.eq_zero_of_le_zero hz] at h'
  constructor
  · intro k j
    rw [phase_mul]
    exact natural_multiple ((Nat.le_mul_of_pos_right _ (pos j).2).trans
      ((h j).le.trans (o.hi _))) _
  intro k j
  rw [phase_mul,o.next_dot,← h,Nat.cast_mul,mul_comm (f j:ℝ),mul_assoc]
  exact natural_multiple ((Nat.le_mul_of_pos_left _ (pos j).1).trans
    ((h j).le.trans (o.hi _))) _

/-- Choose the positions even before assigning an arbitrary divisor
of each multiplier to that digit. -/
theorem divisor_completion (hd : 1 ≤ d) (hr : 1 ≤ r) (o : Orbit x b) :
    ∃ P : Finset ℕ, P.card ≤ bound b r d ∧
      ∀ f : ℕ → ℕ, (∀ j, f j ∣ o.scale j) → ∀ v,
        Completes (fun j i => (f j:ℝ)*x j i) r (range v) (range v ∩ P) := by
  obtain ⟨P,hp,hh⟩ := prefix_completion hd hr o
  refine ⟨P,hp,fun f hf => ?_⟩
  choose g hg using hf
  exact hh _ (split o f g (fun j => (hg j).symm))

end Factor

end
end TwoPrimeWindows.Returns
