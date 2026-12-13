module
public import TwoPrimeWindows.ReturnControl
public import TwoPrimeWindows.ReturnDensity

/-!
# Universal completion of subset sums

The extra disjoint layers are used once, at a cost of order
d² log²(2d). The original deletion bound dominates this cost.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Scale
variable {s d b D B : ℕ}

lemma Fits.layer_count (p : Fits s d b D B) :
    layerCount b D ≤ 3 * X s ^ 4 := by
  have ht : b^2*D ≤ X s^4 := (Nat.mul_le_mul_left _ p.width).trans p.room
  have hp : 0 < X s ^ 4 := Nat.pow_pos (X_pos _)
  rw [layerCount,mul_assoc]
  omega

lemma Fits.layer_cost (p : Fits s d b D B) :
    (2*(wide s d b D B).H+1)*(d*(wide s d b D B).u*layerCount b D) ≤ length s := by
  have hs := p.large
  have hh : 2*(128*(32*s))+1 ≤ 257*(32*s) := by omega
  change (2*(128*(32*s))+1)*(d*(64*(32*s))*layerCount b D) ≤ _
  apply (Nat.mul_le_mul hh (Nat.mul_le_mul
    (Nat.mul_le_mul_right _ p.dim_le) p.layer_count)).trans
  calc
    _ = (257*64*32^2*3) * X s^8 * s^2 := by ring
    _ ≤ length s := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide))
      (Nat.pow_le_pow_right (by omega) (by decide))

theorem Fits.correction_bound (p : Fits s d b D B) :
    (wide s d b D B).correctionCost d b ≤ (32^4+1)*length s := by
  rw [Nat.succ_mul]
  exact Nat.add_le_add p.wide_paid p.layer_cost

lemma Fits.prefix_room (p : Fits s d b D B) :
    20*b*(1+2*(wide s d b D B).correctionCost d b) ≤ (wide s d b D B).v := by
  have hx := X_min p.large
  have hh : (wide s d b D B).correctionCost d b ≤ X s ^ 18 := by
    apply p.correction_bound.trans
    rw [show 18=2+16 by decide,pow_add]
    exact Nat.mul_le_mul (le_trans (by decide : 32^4+1 ≤ (4096:ℕ)^2)
      (Nat.pow_le_pow_left hx _)) (length_lt p.large).le
  have h₁ : 1+2*(wide s d b D B).correctionCost d b ≤ X s ^ 19 := by
    have hp : 0 < X s ^ 18 := Nat.pow_pos (X_pos _)
    rw [pow_succ']
    apply le_trans _ (Nat.mul_le_mul_right _ (by omega : 3 ≤ X s))
    omega
  apply le_trans _ p.wide_length
  apply (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 20 ≤ X s) p.base_le) h₁).trans
  rw [← pow_succ',← pow_add]
  exact Nat.pow_le_pow_right (X_pos _) (by decide)

lemma Fits.correction_room (p : Fits s d b D B) :
    20*b*(1+(wide s d b D B).correctionCost d b) ≤ (wide s d b D B).v :=
  (Nat.mul_le_mul_left _ (by omega)).trans p.prefix_room

end Scale

/-- The bound is uniform in the initial point and the length. -/
def correctionBound (b r d : ℕ) := (32^4+1)*returnLength b r d

variable {b d r : ℕ} {x : ℕ → Fin d → ℝ}

theorem certified_positions (hd : 1 ≤ d) (hr : 1 ≤ r) (o : Orbit x b) :
    ∃ M : Finset (Frequency d), ∀ v : ℕ,
    ∃ P ⊆ range v, P.card ≤ correctionBound b r d ∧
      ∃ J ⊆ P, Certificate x M b r (returnDepth r d) J (range v \ P) := by
  let D := returnDepth r d
  let B := Trig.width r D
  let K := Trig.tensor d B r hr
  let p := Scale.wide (Scale.index b r d) d b D B
  have he : 4*r ≤ 2^(Scale.exponent r) := Nat.le_pow_clog (by decide) _
  have hb : 1 ≤ b := le_trans (by decide : 1 ≤ 2) ((o.lo 0).trans (o.hi 0))
  have hp : 0 < 16*r^4 := Nat.mul_pos (by decide) (Nat.pow_pos hr)
  have fit : Scale.Fits (Scale.index b r d) d b D B :=
    ⟨Scale.index_large ..,hd,hb,Nat.le_mul_of_pos_left _ (by omega : 0 < Scale.exponent r + 6),
      Nat.le_mul_of_pos_left _ hp,Scale.index_room ..⟩
  have hl : K.Localized p.D r := Trig.tensor_localized hd hr he
  have hs : K.Supported p.B := Trig.tensor_supported d B hr
  have h : p.Valid d b := fit.wide_valid
  refine ⟨K.modes,fun v => ?_⟩
  obtain ⟨W,hc⟩ := fit.capacity.cover h o hs v
  obtain ⟨P,hsP,ht,hj⟩ := Budget.certify h hc o hs hl fit.correction_room
  exact ⟨P,hsP,ht.trans (fit.correction_bound.trans
    (Nat.mul_le_mul_left _ (Scale.length_le _ _ hd))),hj⟩

theorem correction_positions (hd : 1 ≤ d) (hr : 1 ≤ r) (o : Orbit x b) (v : ℕ) :
    ∃ P ⊆ range v, P.card ≤ correctionBound b r d ∧
      ∃ J ⊆ P, Controls x b r (returnDepth r d) J (range v \ P) := by
  obtain ⟨M,hm⟩ := certified_positions hd hr o
  obtain ⟨P,hp,ht,J,hj,h⟩ := hm v
  exact ⟨P,hp,ht,J,hj,h.controls⟩

variable {N D : ℕ}
    {A V U P J B C : Finset ℕ}

/-- P is chosen once, before the target C and the exterior word A. -/
def Completes (x : ℕ → Fin d → ℝ) (r : ℕ) (V P : Finset ℕ) : Prop :=
  ∀ C ⊆ V, ∀ A ⊆ V \ P, ∃ B ⊆ P,
    ∀ i, circleDist (pointSum x A i + pointSum x B i - pointSum x C i) < 1/(r:ℝ)

/-- Copy the target on P outside J and freely choose a subset B of J. -/
def completions (x : ℕ → Fin d → ℝ) (r : ℕ) (P J A C : Finset ℕ) :=
  J.powerset.filter fun B => ∀ i, circleDist
    (pointSum x A i + pointSum x ((C ∩ (P \ J)) ∪ B) i - pointSum x C i) < 1/(r:ℝ)

lemma pointSum_union (x : ℕ → Fin d → ℝ) (h : Disjoint A B) :
    pointSum x (A ∪ B) = pointSum x A + pointSum x B :=
  funext fun _ => sum_union h

lemma pointSum_split (x : ℕ → Fin d → ℝ) (hc : C ⊆ V) (hj : J ⊆ P) :
    pointSum x C = pointSum x (C ∩ (V \ P)) + pointSum x (C ∩ (P \ J)) +
      pointSum x (C ∩ J) := by
  have h₁ : Disjoint (C ∩ (V \ P)) (C ∩ (P \ J)) := by rw [disjoint_left]; simp; grind
  have h₂ : Disjoint (C ∩ (V \ P) ∪ C ∩ (P \ J)) (C ∩ J) := by
    rw [disjoint_left]
    intro i hi hi'
    have hm := hj (mem_inter.mp hi').2
    simp only [mem_inter,mem_union,mem_sdiff] at hi hi'
    tauto
  have h₃ : C ∩ (V \ P) ∪ C ∩ (P \ J) ∪ C ∩ J = C := by
    ext i
    have : i ∈ C → i ∈ V := fun hi => hc hi
    simp only [mem_inter,mem_union,mem_sdiff]
    tauto
  rw [← pointSum_union x h₁,← pointSum_union x h₂,h₃]

lemma completions_eq (x : ℕ → Fin d → ℝ) (r : ℕ) (A : Finset ℕ)
    (hc : C ⊆ V) (hj : J ⊆ P) :
    completions x r P J A C =
    matchesAt x r J (pointSum x A - pointSum x (C ∩ (V \ P)) - pointSum x (C ∩ J)) := by
  apply filter_congr
  intro B hb
  have hh : Disjoint (C ∩ (P \ J)) B := by
    rw [disjoint_left]
    exact fun _ hi hm => (mem_sdiff.mp (mem_inter.mp hi).2).2 (mem_powerset.mp hb hm)
  apply forall_congr'
  intro i
  rw [pointSum_union x hh,pointSum_split x hc hj]
  simp only [Pi.add_apply,Pi.sub_apply]
  ring_nf

lemma Controls.count (h : Controls x b r D J (V \ P)) (hb : 1 ≤ b)
    (hj : J ⊆ P) (ha : A ⊆ V \ P) (hc : C ⊆ V) :
    2^J.card < 2^D * (completions x r P J A C).card := by
  rw [completions_eq x r A hc hj]
  refine h _ (fun k => ?_) _ inter_subset_right
  apply (phase_difference ha inter_subset_right).trans
  exact le_mul_of_one_le_left (sum_nonneg fun _ _ => circleDist_nonneg _) (by exact_mod_cast hb)

theorem Controls.completes (h : Controls x b r D J (V \ P)) (hb : 1 ≤ b)
    (hj : J ⊆ P) : Completes x r V P := by
  intro C hc A ha
  have ht := h.count hb hj ha hc
  obtain ⟨B,hB⟩ := card_pos.mp (show 0 < (completions x r P J A C).card by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,mul_zero] at ht
    exact Nat.not_lt_zero _ ht)
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hB
  exact ⟨(C ∩ (P \ J)) ∪ B,union_subset (inter_subset_right.trans sdiff_subset)
    ((mem_powerset.mp h₁).trans hj),h₂⟩

/-- Copy the target on part of P. A fraction greater than 2^(-D)
of all settings on the remaining positions then succeeds. -/
theorem many_completions (hd : 1 ≤ d) (hr : 1 ≤ r) (o : Orbit x b) (v : ℕ) :
    ∃ P ⊆ range v, P.card ≤ correctionBound b r d ∧ ∃ J ⊆ P,
      ∀ C ⊆ range v, ∀ A ⊆ range v \ P,
        2^J.card < 2^(returnDepth r d) * (completions x r P J A C).card := by
  obtain ⟨P,hp,ht,J,hj,h⟩ := correction_positions hd hr o v
  have hb : 1 ≤ b := le_trans (by decide : 1 ≤ 2) ((o.lo 0).trans (o.hi 0))
  exact ⟨P,hp,ht,J,hj,fun _ hc _ ha => h.count hb hj ha hc⟩

/-- A single set of correction positions works simultaneously for
every target subset sum and every assignment of the exterior bits. -/
theorem universal_completion (hd : 1 ≤ d) (hr : 1 ≤ r) (o : Orbit x b) (v : ℕ) :
    ∃ P ⊆ range v, P.card ≤ correctionBound b r d ∧
      ∀ C ⊆ range v, ∀ A ⊆ range v \ P, ∃ B ⊆ P,
        ∀ i, circleDist (pointSum x A i + pointSum x B i - pointSum x C i) < 1/(r:ℝ) := by
  obtain ⟨P,hp,ht,J,hj,h⟩ := correction_positions hd hr o v
  have hb : 1 ≤ b := le_trans (by decide : 1 ≤ 2) ((o.lo 0).trans (o.hi 0))
  exact ⟨P,hp,ht,h.completes hb hj⟩

/-- A bounded sublist whose subset sums approximate every subset sum
of the original list. -/
theorem approximate_sublist (hd : 1 ≤ d) (hr : 1 ≤ r) (o : Orbit x b) (v : ℕ) :
    ∃ P ⊆ range v, P.card ≤ correctionBound b r d ∧
      ∀ C ⊆ range v, ∃ B ⊆ P,
        ∀ i, circleDist (pointSum x B i - pointSum x C i) < 1/(r:ℝ) := by
  obtain ⟨P,hp,ht,h⟩ := universal_completion hd hr o v
  refine ⟨P,hp,ht,fun C hc => ?_⟩
  simpa only [pointSum,sum_empty,zero_add] using h C hc ∅ (empty_subset _)

/-- The returning words project onto the entire cube of exterior
assignments. The number of positions dropped is bounded uniformly in v. -/
theorem full_projection (hd : 1 ≤ d) (hr : 1 ≤ r) (o : Orbit x b) (v : ℕ) :
    ∃ P ⊆ range v, P.card ≤ correctionBound b r d ∧
      ∀ A ⊆ range v \ P, ∃ B ∈ returning x r (range v), B \ P = A := by
  obtain ⟨P,hp,ht,h⟩ := universal_completion hd hr o v
  refine ⟨P,hp,ht,fun A ha => ?_⟩
  obtain ⟨B,hB,hb⟩ := h ∅ (empty_subset _) A ha
  have hu : A ∪ B ⊆ range v := union_subset (ha.trans sdiff_subset) (hB.trans hp)
  have hd' : Disjoint A B := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (ha hi)).2 (hB hj)
  refine ⟨A ∪ B,mem_returning.mpr ⟨hu,fun i => ?_⟩,?_⟩
  · rw [pointSum_union x hd',Pi.add_apply]
    simpa only [pointSum,sum_empty,sub_zero] using hb i
  ext j
  rw [mem_sdiff,mem_union]
  exact ⟨fun hy => hy.1.resolve_right (fun he => hy.2 (hB he)),
    fun he => ⟨.inl he,(mem_sdiff.mp (ha he)).2⟩⟩

/-- The all-ones target on an avoiding list cannot be approximated by
any proper sublist. This supplies the matching lower examples. -/
theorem Avoids.all_ones (h : Avoids x r V) (hb : B ⊆ V)
    (hc : ∀ i, circleDist (pointSum x B i - pointSum x V i) < 1/(r:ℝ)) :
    B = V := by
  apply Subset.antisymm hb
  intro j hj
  by_contra hn
  obtain ⟨i,hi⟩ := h (V \ B) sdiff_subset ⟨j,mem_sdiff.mpr ⟨hj,hn⟩⟩
  have he : pointSum x (V \ B) i + pointSum x B i = pointSum x V i := sum_sdiff hb
  have hh := hc i
  rw [show pointSum x B i - pointSum x V i = (-1:ℤ)*pointSum x (V \ B) i by
    push_cast; linarith only [he]] at hh
  exact (hi.trans (norm_unit_multiple (by decide : (-1:ℤ) ≠ 0) (by decide) _)).not_gt hh

end
end TwoPrimeWindows.Returns
