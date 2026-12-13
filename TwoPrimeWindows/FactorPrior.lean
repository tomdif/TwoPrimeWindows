module
public import TwoPrimeWindows.FactorTight
public import TwoPrimeWindows.FactorRates

/-!
# A mark and its predecessor at a specified length

Count the nonmarked predecessors of the starts of all runs of marks.
There is one per run, with a possible exception at the first index.
All of them can be used when testing for large retained weight.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

def baseline (b : ℕ) := ((b:ℝ)^2-b)/3

def fixedCenter (l b : ℕ) := 2*baseline b + (ratio l-1)*b/3

def isolateWeight (b : ℕ) := unitScale b / ((b:ℝ)^2+1)

variable {b l j m : ℕ} {P : Finset ℕ}

lemma iso_lower (hb : 5 ≤ b) : 1 ≤ isolateWeight b := by
  rw [isolateWeight,le_div_iff₀ (by positivity),unitScale]
  linarith only [show (5:ℝ) ≤ b by exact_mod_cast hb]

lemma iso_upper (hb : 5 ≤ b) : isolateWeight b ≤ 3/2 := by
  rw [isolateWeight,div_le_iff₀ (by positivity),unitScale]
  nlinarith only [show (5:ℝ) ≤ b by exact_mod_cast hb]

def quota (b : ℕ) := ⌊2*baseline b+3⌋₊

lemma quota_lt (b : ℕ) : 2*baseline b+2 < (quota b:ℝ) := by
  unfold quota
  linarith only [Nat.lt_floor_add_one (2*baseline b+3)]

lemma base_nonneg (hb : 5 ≤ b) : 0 ≤ baseline b := by
  unfold baseline
  nlinarith only [show (5:ℝ) ≤ b by exact_mod_cast hb]

lemma quota_le (hb : 5 ≤ b) : (quota b:ℝ) ≤ 2*baseline b+3 :=
  Nat.floor_le (by linarith only [base_nonneg hb])

lemma quota_large (hb : 5 ≤ b) : unitScale b/3 < (quota b:ℝ) := by
  apply lt_of_le_of_lt _ (quota_lt b)
  unfold unitScale baseline
  nlinarith only [show (5:ℝ) ≤ b by exact_mod_cast hb]

lemma quota_paid (hb : 5 ≤ b) :
    2*(unitScale b/3) < (isolateWeight b + 1/(b:ℝ))*(quota b:ℝ) := by
  have hp : (5:ℝ) ≤ b := by exact_mod_cast hb
  have ht : 0 < (b:ℝ) := by linarith only [hp]
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_left (quota_lt b) (by
    unfold isolateWeight unitScale; positivity))
  unfold baseline isolateWeight unitScale
  field_simp
  nlinarith only [hp]

lemma cost_bound {ρ d S : ℝ} (hb : 5 ≤ b) (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 2)
    (hd : d ≤ 2*baseline b+3) (hs : isolateWeight b*d ≤ 2*S) :
    d+(ρ-1)*(unitScale b/3-S) ≤ 2*baseline b + (ρ-1)*b/3+4 := by
  have he : unitScale b/3 - isolateWeight b*baseline b ≤ (b:ℝ)/3+2/3 := by
    unfold isolateWeight baseline unitScale
    field_simp
    linarith
  have hc : 0 ≤ 2-(ρ-1)*isolateWeight b := by
    linarith only [mul_le_mul (show ρ-1 ≤ 1 by linarith) (iso_upper hb)
      (zero_le_one.trans (iso_lower hb)) zero_le_one]
  linarith only [mul_le_mul_of_nonneg_left hd hc,mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hρ),
    mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hρ),hρ',
    mul_nonneg (sub_nonneg.mpr hρ) (zero_le_one.trans (iso_lower hb))]

lemma count_bound {k t S : ℝ} (hb : 5 ≤ b) (ht : t ≤ k)
    (hs : k+(isolateWeight b-1)*t ≤ S)
    (hu : S+(1/(b:ℝ))*((quota b:ℝ)-k) ≤ unitScale b/3) :
    k+t < (quota b:ℝ) := by
  have hp : (5:ℝ) ≤ b := by exact_mod_cast hb
  have hv : 1/(b:ℝ) ≤ 1/5 := one_div_le_one_div_of_le (by norm_num) hp
  by_contra! hn
  linarith only [quota_paid hb,hu,hs,
    mul_le_mul_of_nonneg_left ht
      (show 0 ≤ 2-isolateWeight b-1/(b:ℝ) by linarith only [hv,iso_upper hb]),
    mul_le_mul_of_nonneg_left hn
      (show 0 ≤ isolateWeight b-1/(b:ℝ) by linarith only [hv,iso_lower hb])]

namespace Weights

variable (w : Weights b)

def tails (m : ℕ) := (w.marks m).filter fun i => w.value (i+1) < 1

def shifted (m : ℕ) := (range m).filter fun i => i+1 ∈ w.marks m

def prior (m : ℕ) := w.shifted m \ w.marks m

def headsCost (m : ℕ) := (w.marks m).card + (w.tails m).card

lemma shifted_image (m : ℕ) : (w.shifted m).image (fun j => j+1) = (w.marks m).erase 0 := by
  ext i
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact mem_erase.mpr ⟨by omega,(mem_filter.mp hj).2⟩
  intro h
  obtain ⟨hne,hi⟩ := mem_erase.mp h
  have hh := (w.mem_marks.mp hi).1
  exact mem_image.mpr ⟨i-1,mem_filter.mpr ⟨mem_range.mpr (by omega),by
    rw [Nat.sub_add_cancel (by omega)]; exact hi⟩,by omega⟩

lemma ends_marks (m : ℕ) : w.marks m \ w.shifted m = ends (w.marks m) := by
  ext i
  rw [mem_sdiff,mem_ends]
  by_cases hi : i ∈ w.marks m
  · have hs : i ∈ range m := mem_range.mpr (w.mem_marks.mp hi).1
    simp [shifted,hi,hs]
  exact iff_of_false (fun h => hi h.1) (fun h => hi h.1)

lemma tails_bounds (m : ℕ) :
    (w.tails m).card ≤ (ends (w.marks m)).card ∧
      (ends (w.marks m)).card ≤ (w.tails m).card + 1 := by
  constructor
  · refine card_le_card (fun i hi => ?_)
    obtain ⟨hi,hl⟩ := mem_filter.mp hi
    exact mem_ends.mpr ⟨hi,fun h => hl.not_ge (w.mem_marks.mp h).2⟩
  apply le_trans _ (card_insert_le (m-1) (w.tails m))
  refine card_le_card (fun i hi => ?_)
  obtain ⟨hi,hn⟩ := mem_ends.mp hi
  have hh := (w.mem_marks.mp hi).1
  rcases lt_or_ge (i+1) m with hl|hl
  · exact mem_insert_of_mem (mem_filter.mpr ⟨hi,lt_of_not_ge fun h =>
      hn (w.mem_marks.mpr ⟨hl,h⟩)⟩)
  exact mem_insert.mpr (Or.inl (by omega))

lemma prior_bounds (m : ℕ) :
    (w.tails m).card ≤ (w.prior m).card+1 ∧ (w.prior m).card ≤ (w.tails m).card+1 := by
  have hi : Set.InjOn (fun j : ℕ => j+1) ↑(w.shifted m) :=
    fun _ _ _ _ h => Nat.add_right_cancel h
  have hc := card_image_of_injOn hi
  rw [w.shifted_image] at hc
  have h₁ := card_erase_le (s:=w.marks m) (a:=0)
  have h₂ := card_le_card (show w.marks m ⊆ insert 0 ((w.marks m).erase 0) by
    intro i hi
    exact mem_insert.mpr ((eq_or_ne i 0).imp_right fun h => mem_erase.mpr ⟨h,hi⟩))
  have h₃ := card_insert_le 0 ((w.marks m).erase 0)
  have h₄ := card_sdiff_add_card_inter (w.marks m) (w.shifted m)
  have h₅ := card_sdiff_add_card_inter (w.shifted m) (w.marks m)
  rw [w.ends_marks,inter_comm] at h₄
  obtain ⟨h,h'⟩ := w.tails_bounds m
  unfold prior
  omega

lemma before_prior (m : ℕ) : w.before m ⊆ w.prior m := by
  intro j hj
  have hu := w.mem_openSlots.mp (w.before_open _ hj)
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hu.1,w.before_mark hj⟩,
    fun h => hu.2.2.2.not_ge (w.mem_marks.mp h).2⟩

lemma fee_eq (m : ℕ) : ∑ j ∈ w.marks m, w.fee j = (w.headsCost m:ℝ) := by
  have he (j : ℕ) : w.fee j = 1 + (if w.value (j+1)<1 then (1:ℝ) else 0) := by
    unfold fee
    split <;> norm_num
  simp only [he,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_boole,headsCost,tails,
    Nat.cast_add]

lemma tail_mass (hs : w.Separated) (m : ℕ) :
    ((w.marks m).card:ℝ) + (isolateWeight b-1)*(w.tails m).card ≤
      ∑ i ∈ w.marks m, w.value i := by
  have hu (i : ℕ) (hi : i ∈ w.marks m) :
      1 + (isolateWeight b-1)*(if w.value (i+1) < 1 then (1:ℝ) else 0) ≤ w.value i := by
    have hh := (w.mem_marks.mp hi).2
    split
    next he =>
      have ht := hs _ hh he
      rw [discount,div_mul_eq_mul_div,le_div_iff₀ (by
        have hp := (w.lo 0).trans (w.hi 0)
        have : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
        unfold unitScale
        positivity)] at ht
      have h : isolateWeight b ≤ w.value i := by
        rw [isolateWeight,div_le_iff₀ (by positivity)]
        linarith only [ht]
      linarith only [h]
    linarith only [hh]
  have hh := sum_le_sum hu
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one,sum_boole,mul_comm] at hh
  unfold tails
  linarith only [hh]

/-- Every position immediately before a mark contributes at least
1/b, even if the position itself is not clean. -/
def PriorBound : Prop := ∀ j, 1 ≤ w.value (j+1) → 1/(b:ℝ) ≤ w.value j

def Capped (m : ℕ) : Prop :=
  ∀ P ⊆ range (m+1), P.card ≤ quota b + 1 → (∑ i ∈ P, w.value i) ≤ unitScale b/3

lemma prior_range (m : ℕ) : w.prior m ⊆ range (m+1) :=
  sdiff_subset.trans ((filter_subset ..).trans (range_mono (Nat.le_succ _)))

lemma marks_range (m : ℕ) : w.marks m ⊆ range (m+1) :=
  (filter_subset ..).trans (range_mono (Nat.le_succ _))

lemma marks_prior (m : ℕ) : Disjoint (w.marks m) (w.prior m) :=
  disjoint_left.mpr fun _ hi hh => (mem_sdiff.mp hh).2 hi

lemma prior_mass (hp : w.PriorBound) (hs : P ⊆ w.prior m) :
    (1/(b:ℝ))*(P.card:ℝ) ≤ ∑ i ∈ P, w.value i := by
  have he (i : ℕ) (hi : i ∈ P) : 1/(b:ℝ) ≤ w.value i :=
    hp i (w.mem_marks.mp (mem_filter.mp (mem_sdiff.mp (hs hi)).1).2).2
  simpa only [sum_const,nsmul_eq_mul,mul_comm] using sum_le_sum he

lemma capped_count (hb : 5 ≤ b) (hs : w.Separated) (hp : w.PriorBound)
    (hc : w.Capped m) : w.headsCost m ≤ quota b := by
  have hk : (w.marks m).card ≤ quota b := by
    by_contra! hn
    obtain ⟨P,hp',he⟩ := exists_subset_card_eq hn
    have hh := hc P (hp'.trans (w.marks_range m)) he.le
    have hz := sum_le_sum (s:=P) (fun _ hi => (w.mem_marks.mp (hp' hi)).2)
    rw [sum_const,nsmul_eq_mul,mul_one,he,Nat.cast_succ] at hz
    linarith only [hh,hz,quota_large hb]
  unfold headsCost
  by_contra! hn
  have hh := (w.prior_bounds m).1
  obtain ⟨D,hd,he⟩ := exists_subset_card_eq
    (show quota b - (w.marks m).card ≤ (w.prior m).card by omega)
  have hu := hc (w.marks m ∪ D) (union_subset (w.marks_range m) (hd.trans (w.prior_range m)))
    ((card_union_le ..).trans (by omega))
  rw [sum_union ((w.marks_prior m).mono_right hd)] at hu
  have hm := w.prior_mass hp hd
  rw [he,Nat.cast_sub hk] at hm
  have ht : ((w.tails m).card:ℝ) ≤ (w.marks m).card :=
    by exact_mod_cast (show (w.tails m).card ≤ (w.marks m).card from card_le_card (filter_subset ..))
  have hl := count_bound hb ht (w.tail_mass hs m) (by linarith only [hu,hm])
  have hi : (quota b:ℝ) < ((w.marks m).card:ℝ) + (w.tails m).card := by exact_mod_cast hn
  exact hl.not_ge hi.le

lemma capped_sum (hc : w.Capped m) (hh : w.headsCost m ≤ quota b) :
    (∑ i ∈ w.marks m, w.value i) + ∑ i ∈ w.before m, w.value i ≤ unitScale b/3 := by
  rw [← sum_union ((w.marks_prior m).mono_right (w.before_prior _))]
  refine hc _ (union_subset (w.marks_range m) ((w.before_prior _).trans (w.prior_range m)))
    ((card_union_le ..).trans ?_)
  have he := (card_le_card (w.before_prior m)).trans (w.prior_bounds m).2
  unfold headsCost at hh
  omega

lemma capped_weight (hb : 5 ≤ b) (hs : w.Separated) (m : ℕ) :
    isolateWeight b*(w.headsCost m:ℝ) ≤ 2*∑ i ∈ w.marks m, w.value i := by
  have ht : ((w.tails m).card:ℝ) ≤ (w.marks m).card :=
    by exact_mod_cast (show (w.tails m).card ≤ (w.marks m).card from card_le_card (filter_subset ..))
  rw [headsCost,Nat.cast_add]
  linarith only [w.tail_mass hs m,
    mul_le_mul_of_nonneg_left ht (by linarith only [iso_upper hb] : 0 ≤ 2-isolateWeight b)]

end Weights

lemma priorBound {x : ℕ → Fin 1 → ℝ} (hb : 5 ≤ b) (o : Orbit x b) :
    (weights o).PriorBound := by
  have hn : Between x x b := by
    simpa using split o (fun _ => 1) o.scale (fun _ => one_mul _)
  intro i hi
  have hh := hi.trans (lower o hn (i+1))
  change _ ≤ weight x b i
  have hp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  rw [div_le_iff₀ hp]
  unfold unitScale at hh
  linarith only [hh,mul_le_mul_of_nonneg_left (weight_next o i) hp.le]

end Factor.Scalar

end
end TwoPrimeWindows.Returns
