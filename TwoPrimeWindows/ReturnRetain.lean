module
public import TwoPrimeWindows.ReturnWide

/-!
# Selecting positions that preserve Fourier damping

Take many disjoint layers of approximants. At each frequency, either
the retained positions already give strong damping or some layer has
no carries. In the second case every omitted position has small phase.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset Real
noncomputable section

variable {d b B v H L D : ℕ} {δ : ℝ} {x : ℕ → Fin d → ℝ}
    {S : Spectrum (Frequency d)} {I J U A : Finset ℕ} {k : Frequency d}

/-- Keep the chosen neighborhoods and the ends removed by trimming. -/
def retain (H : ℕ) (I A : Finset ℕ) := (I ∩ band H A) ∪ (I \ trim H I)

lemma retain_sub (H : ℕ) (I A : Finset ℕ) : retain H I A ⊆ I :=
  union_subset inter_subset_left sdiff_subset

lemma outside_retain {j : ℕ} (hj : j ∈ I \ retain H I A) :
    j ∈ trim H I ∧ j ∉ band H A := by
  simp only [mem_sdiff,retain,mem_union,mem_inter] at hj
  grind

lemma trim_retain (H : ℕ) (I A : Finset ℕ) :
    A ∩ trim H I ⊆ A ∩ trim H (retain H I A) := by
  intro j hj
  obtain ⟨ha,hj⟩ := mem_inter.mp hj
  refine mem_inter.mpr ⟨ha,mem_trim.mpr fun i hi => ?_⟩
  exact mem_union.mpr (.inl (mem_inter.mpr
    ⟨mem_trim.mp hj i hi,mem_band.mpr ⟨j,ha,by omega⟩⟩))

lemma retain_cost {V : Finset ℕ} (hi : I ⊆ V) (H : ℕ) (A : Finset ℕ) :
    (V \ I ∪ retain H I A).card ≤ (V \ trim H I).card + (2*H+1)*A.card := by
  have hsub : V \ I ∪ retain H I A ⊆ V \ trim H I ∪ band H A := by
    intro j hj
    rcases mem_union.mp hj with h|h
    · exact mem_union.mpr (.inl (sdiff_subset_sdiff subset_rfl (trim_sub H I) h))
    rcases mem_union.mp h with h|h
    · exact mem_union.mpr (.inr (mem_inter.mp h).2)
    exact mem_union.mpr (.inl (sdiff_subset_sdiff hi subset_rfl h))
  exact (card_le_card hsub).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (band_size H A) _))

lemma Orbit.zero_carry (o : Orbit x b) (j : ℕ) : o.carry 0 j = 0 := by
  have hf : ⌊(1:ℝ)/2⌋ = 0 := Int.floor_eq_iff.mpr (by norm_num)
  simp only [carry,dot_zero_left,zero_add,hf,mul_zero,sub_zero]

lemma Orbit.carry_free {a : ℕ} (o : Orbit x b)
    (h : ∀ j ∈ edges H U, o.carry k j = 0) (ha : a ∈ U) :
    circleDist (dot k (x a)) ≤ (1/2:ℝ)^H := by
  have hc : ∀ i < H, o.carry k (a+i) = o.carry 0 (a+i) :=
    fun i hi => (h _ (mem_edges.mpr ⟨a,ha,i,hi,rfl⟩)).trans (o.zero_carry _).symm
  have hl := o.common_carries hc
  have hz : lift 0 = 0 := by
    rw [lift_unique 0 (by norm_num) (by norm_num)]
    norm_num
  simpa only [dot_zero_left,hz,sub_zero,circleDist] using hl

theorem omitted_phase {f : ℕ → Finset ℕ}
    (hf : ∀ i < L, f i ⊆ A ∩ trim H J)
    (hd : ∀ i < L, ∀ l < i, ∀ a ∈ f i, ∀ b ∈ f l, a+H < b ∨ b+H < a)
    (hcover : ∀ j ∈ U, ∀ i < L, Approx x δ (f i) j)
    (o : Orbit x b) (m : Models S x B) (p : Precision d B H v δ)
    (ha : A.card ≤ v) (hl : 0 < L) (hk : k ∈ S.modes)
    (he : (b:ℝ)^2 * S.energy J k < L) :
    ∀ j ∈ U, circleDist (dot k (x j)) ≤ 1/(100*v:ℝ) := by
  obtain ⟨i,hi,hu⟩ := low_layer S hl hf hd k
  have h0 (j : ℕ) (hj : j ∈ edges H (f i)) : o.carry k j = 0 := by
    by_contra hn
    have hs := o.jump_energy hn m
    have hh : S.signal k j ≤ S.energy (edges H (f i)) k :=
      single_le_sum (f:=S.signal k) (fun _ _ => (S.range ..).1) hj
    have hb := hs.trans (mul_le_mul_of_nonneg_left hh (sq_nonneg _))
    have h₁ := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) L)
    have h₂ := mul_le_mul_of_nonneg_left hu (sq_nonneg (b:ℝ))
    linarith only [h₁,h₂,he]
  intro j hj
  have hcard := (card_le_card ((hf i hi).trans inter_subset_left)).trans ha
  have hbox : ∀ l, |(k l:ℝ)| ≤ 2*B :=
    fun l => (m.box k hk l).trans (by linarith only [Nat.cast_nonneg (α:=ℝ) B])
  exact ((hcover j hj i hi).project hcard hbox (by positivity)
    (fun _ hm => o.carry_free h0 hm)).trans p.close

theorem Adequate.omitted (a : Adequate (Approx x δ) H L A (trim H I))
    (o : Orbit x b) (m : Models S x B) (p : Precision d B H v δ)
    (ha : A.card ≤ v) (hl : 0 < L) (hk : k ∈ S.modes)
    (he : (b:ℝ)^2 * S.energy (retain H I A) k < L) :
    ∀ j ∈ I \ retain H I A, circleDist (dot k (x j)) ≤ 1/(100*v:ℝ) := by
  obtain ⟨f,hf,hd,hcover⟩ := a
  refine omitted_phase (fun l h => (hf l h).trans (trim_retain ..)) hd ?_ o m p ha hl hk he
  intro j hj
  obtain ⟨hj,hj'⟩ := outside_retain hj
  exact hcover j hj hj'

/-- If all phases are small on a few runs, even a bounded integer
linear combination of them is small. -/
theorem Orbit.small_variation (o : Orbit x b) (hv : 0 < v) (hb : b ≤ v)
    (ht : 20*b*(ends U).card ≤ v)
    (hc : ∀ j ∈ U, circleDist (dot k (x j)) ≤ 1/(100*v:ℝ)) :
    (b:ℝ)*variation x U k ≤ 1/1000 := by
  have hp : 0 < (v:ℝ) := by exact_mod_cast hv
  have he : 2*(b:ℝ)*(1/(100*v:ℝ)) < 1 := by
    field_simp
    linarith only [hp,show (b:ℝ) ≤ v by exact_mod_cast hb]
  have step (j : ℕ) (hj : j ∈ U) :
      2*circleDist (dot k (x j)) ≤ circleDist (dot k (x (j+1))) + 0 := by
    rw [mul_comm,add_zero]
    exact o.small_step ((mul_le_mul_of_nonneg_left (hc j hj) (by positivity)).trans_lt he)
  have h := variation_ends (g:=fun _ => 0) (fun _ => le_rfl) step
  rw [sum_const_zero,add_zero] at h
  have hu := variation_const (I:=ends U) (fun j hj => hc j (mem_ends.mp hj).1)
  apply le_trans (mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left hu (by norm_num))) (by positivity : 0 ≤ (b:ℝ)))
  field_simp
  linarith only [show 20*(b:ℝ)*(ends U).card ≤ v by exact_mod_cast ht]

lemma Models.variation_energy (m : Models S x B) (U : Finset ℕ) (k : Frequency d) :
    S.energy U k ≤ 8*variation x U k := by
  rw [variation,mul_sum]
  refine sum_le_sum fun j _ => (m.upper ..).trans ?_
  have hh := circleDist_max (dot k (x j))
  linarith only [mul_le_mul_of_nonneg_left hh (circleDist_nonneg (dot k (x j)))]

lemma Spectrum.high_damping (S : Spectrum (Frequency d))
    (he : 2*(D:ℝ) ≤ S.energy J k) : S.damping J k ≤ (1/2:ℝ)^D := by
  apply (S.damping_upper J k).trans
  have h : exp (-1) ≤ 1/2 := by
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp 1])
  apply le_trans _ (pow_le_pow_left₀ (exp_nonneg _) h D)
  rw [← exp_nat_mul]
  exact Real.exp_le_exp.mpr (by linarith only [he])

lemma Spectrum.retain_damping (S : Spectrum (Frequency d)) (hj : J ⊆ I)
    (he : S.energy (I \ J) k ≤ 1/32) : S.damping J k ≤ 32/31 * S.damping I k := by
  have hh : (31:ℝ)/32 ≤ S.damping (I \ J) k := by
    apply le_trans _ (S.damping_lower ..)
    linarith only [he,add_one_le_exp (-S.energy (I \ J) k)]
  have ht : S.damping (I \ J) k * S.damping J k = S.damping I k := prod_sdiff hj
  rw [← ht]
  linarith only [mul_le_mul_of_nonneg_right hh (S.damping_pos J k).le]

/-- The retained positions lose very little in the score. -/
theorem Spectrum.retain_score (S : Spectrum (Frequency d)) (hj : J ⊆ I)
    (hl : ∀ k ∈ S.modes, S.energy J k < 2*(D:ℝ) → S.energy (I \ J) k ≤ 1/32) :
    S.score J 1 ≤ 32/31*S.score I 1 + (1/2:ℝ)^D := by
  have hh (k : Frequency d) (hk : k ∈ S.modes) :
      S.mass J 1 k ≤ 32/31*S.mass I 1 k + (1/2:ℝ)^D*S.weight k := by
    have hn := S.nonneg k hk
    rcases le_or_gt (2*(D:ℝ)) (S.energy J k) with he|he
    · apply le_add_of_nonneg_of_le
        (mul_nonneg (by norm_num) (S.mass_nonneg _ _ hk))
      rw [mass,pow_one,mul_comm ((1/2:ℝ)^D)]
      exact mul_le_mul_of_nonneg_left (S.high_damping he) hn
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [mass,mass,pow_one,pow_one,mul_left_comm (32/31:ℝ)]
    exact mul_le_mul_of_nonneg_left (S.retain_damping hj (hl k hk he)) hn
  have hw := sum_le_sum hh
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hw
  exact hw.trans (add_le_add le_rfl (mul_le_of_le_one_right (by positivity) S.total))

end
end TwoPrimeWindows.Returns
