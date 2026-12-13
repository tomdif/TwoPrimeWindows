module
public import TwoPrimeWindows.ReturnPacking
public import TwoPrimeWindows.ReturnEnds

/-!
# The two operations at low energy

A moderate phase gives a digit packing with many choices. Without
such a phase, smallness propagates forward along each interval,
so the next step introduces no new right endpoint.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

variable {v H B d m R T b U n a j : ℕ} {ε E : ℝ}
    {x : ℕ → Fin d → ℝ} {I J : Finset ℕ} {k : Frequency d}
    {S : Spectrum (Frequency d)}

structure SparseBounds (d B b v H m R T U : ℕ) (ε E : ℝ) : Prop where
  digits : 0 < m
  binary : 0 < R
  scaled : 0 < T
  tau : 0 ≤ ε
  total : (v:ℝ)*(2*(R*ε)) ≤ 1/8
  small : (m:ℝ)*(b*ε) < 1/2
  decay : 2*((R:ℝ)*m*(1/2:ℝ)^H) ≤ ε
  split : (b:ℝ)^2*E ≤ U
  cheap : E ≤ U
  bcap : (2*(R*1*B)+1)^d < (1+1)^R
  scap : (2*(T*m*B)+1)^d < (m+1)^T

structure Sparse (x : ℕ → Fin d → ℝ) (B H m R T : ℕ) (ε : ℝ)
    (I : Finset ℕ) (n a : ℕ) : Prop where
  binary : Packed x B I 1 ε n
  scaled : Packed x B I m ((1/2:ℝ)^H) a
  count : a ≤ n
  total : n < R
  rare : a < T

lemma Sparse.start (s : SparseBounds d B b v H m R T U ε E) :
    Sparse x B H m R T ε I 0 0 :=
  ⟨.start,.start,le_rfl,s.binary,s.scaled⟩

lemma Sparse.mono (h : Sparse x B H m R T ε I n a) (hs : J ⊆ I) :
    Sparse x B H m R T ε J n a :=
  ⟨h.binary.mono hs,h.scaled.mono hs,h.count,h.total,h.rare⟩

lemma SparseBounds.decay_le (s : SparseBounds d B b v H m R T U ε E) :
    (1/2:ℝ)^H ≤ ε := by
  have hr : (1:ℝ) ≤ R := by exact_mod_cast s.binary
  have hm : (1:ℝ) ≤ m := by exact_mod_cast s.digits
  apply le_trans _ s.decay
  apply le_trans _ (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2))
  exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hr hm)

lemma Sparse.adjoin_peak (h : Sparse x B H m R T ε I n a)
    (s : SparseBounds d B b v H m R T U ε E)
    (hs : J ⊆ I) (hb : ∀ i, |(k i:ℝ)| ≤ B)
    (hw : ∃ l ∈ I, 2*((R:ℝ)*ε) < circleDist (dot k (x l))) (hc : ∀ l ∈ J, circleDist (dot k (x l)) ≤ ε) :
    Sparse x B H m R T ε J (n+1) a := by
  have h' := h.binary.binary_peak h.total.le s.tau hs hb hw hc
  refine ⟨h',h.scaled.mono hs,Nat.le_succ_of_le h.count,?_,h.rare⟩
  have hl := h.total
  by_contra hn
  have he : n+1 = R := by omega
  have hu := h'.bound
  rw [he] at hu
  exact s.bcap.not_ge hu

lemma Sparse.adjoin (h : Sparse x B H m R T ε I n a)
    (s : SparseBounds d B b v H m R T U ε E)
    (hv : I.card ≤ v) (hs : J ⊆ I) (hb : ∀ i, |(k i:ℝ)| ≤ B)
    (hw : 1/8 < variation x I k) (hc : ∀ l ∈ J, circleDist (dot k (x l)) ≤ ε) :
    Sparse x B H m R T ε J (n+1) a :=
  h.adjoin_peak s hs hb (peak_of_variation hv s.tau s.total hw) hc

lemma Sparse.adjoin_both_peak (h : Sparse x B H m R T ε I n a)
    (s : SparseBounds d B b v H m R T U ε E)
    (hs : J ⊆ I) (hb : ∀ i, |(k i:ℝ)| ≤ B)
    (hw : ∃ l ∈ I, 2*((R:ℝ)*ε) < circleDist (dot k (x l))) (hj : j ∈ I) (hl : ε ≤ circleDist (dot k (x j)))
    (hu : (m:ℝ)*circleDist (dot k (x j)) < 1/2)
    (hc : ∀ l ∈ J, circleDist (dot k (x l)) ≤ (1/2:ℝ)^H) :
    Sparse x B H m R T ε J (n+1) (a+1) := by
  have h' := h.adjoin_peak s hs hb hw (fun l hh => (hc l hh).trans s.decay_le)
  have ha := h.scaled.scaled (h.count.trans_lt h.total) s.digits s.decay hs hb hj hl hu hc
  refine ⟨h'.binary,ha,Nat.succ_le_succ h.count,h'.total,?_⟩
  have hl' := h.rare
  by_contra hn
  have he : a+1 = T := by omega
  have hy := ha.bound
  rw [he] at hy
  exact s.scap.not_ge hy

lemma Sparse.adjoin_both (h : Sparse x B H m R T ε I n a)
    (s : SparseBounds d B b v H m R T U ε E)
    (hv : I.card ≤ v) (hs : J ⊆ I) (hb : ∀ i, |(k i:ℝ)| ≤ B)
    (hw : 1/8 < variation x I k) (hj : j ∈ I) (hl : ε ≤ circleDist (dot k (x j)))
    (hu : (m:ℝ)*circleDist (dot k (x j)) < 1/2)
    (hc : ∀ l ∈ J, circleDist (dot k (x l)) ≤ (1/2:ℝ)^H) :
    Sparse x B H m R T ε J (n+1) (a+1) :=
  h.adjoin_both_peak s hs hb (peak_of_variation hv s.tau s.total hw) hj hl hu hc

/-- Deleting high phases costs at most the energy times the square
of the reciprocal distance scale, up to the scalar lower bound. -/
lemma Models.remove (p : Models S x B) (he : S.energy I k ≤ E)
    (h : ∀ i ∈ I, (m:ℝ)*circleDist (dot k (x i)) < 1/2 → i ∈ J) :
    ((I \ J).card:ℝ) ≤ (m:ℝ)^2 * E := by
  have hr (i : ℕ) (hi : i ∈ I \ J) : 1 ≤ (m:ℝ)^2 * S.signal k i := by
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    have hh : (1:ℝ) ≤ 2*((m:ℝ)*circleDist (dot k (x i))) := by
      linarith only [not_lt.mp (mt (h i hi) hn)]
    have hu := pow_le_pow_left₀ (by norm_num) hh 2
    apply le_trans _ (mul_le_mul_of_nonneg_left (p.lower k i) (sq_nonneg (m:ℝ)))
    linarith only [hu]
  have hh := sum_le_sum hr
  rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    ((S.energy_mono sdiff_subset k).trans he) (sq_nonneg _))

lemma Orbit.small_run (o : Orbit x b) (hj : j ∈ trim H I)
    (hc : ∀ l ∈ I, (b:ℝ)*circleDist (dot k (x l)) < 1/2) :
    circleDist (dot k (x j)) ≤ (1/2:ℝ)^H := by
  induction H generalizing j with
  | zero => rw [pow_zero]; linarith only [circleDist_max (dot k (x j))]
  | succ H ih =>
    have h₁ := hc j (trim_sub _ _ hj)
    have hs : j+1 ∈ trim H I := by
      refine mem_trim.mpr fun i hi => ?_
      rw [add_assoc]
      exact mem_trim.mp hj _ (by omega)
    have h' := o.small_step (j:=j) (k:=k) (by linarith only [h₁])
    rw [pow_succ]
    linarith only [h',ih hs]

/-- A moderate phase allows a many-digit packing. First shorten all
runs, then erase the high phases and shorten the remaining runs. -/
theorem Sparse.moderate_on {L f : ℕ} {C : Finset ℕ} {Y : ℝ}
    (h : Sparse x B H m R T ε I n a)
    (s : SparseBounds d B f v H m R T U ε E) (o : Orbit x b)
    (p : Models S x B) (hh : 0 < H)
    (hk : k ∈ S.modes) (he : S.energy C k ≤ Y) (hy : (b:ℝ)^2*Y ≤ U)
    (hc : C ⊆ trim H I) (hu' : (ends C).card ≤ (ends I).card)
    (hl' : (trim H I).card ≤ C.card + L)
    (hw : ∃ l ∈ I, 2*((R:ℝ)*ε) < circleDist (dot k (x l)))
    (hj : j ∈ I) (hl : ε ≤ circleDist (dot k (x j)))
    (hu : (m:ℝ)*circleDist (dot k (x j)) < 1/2) :
    ∃ J ⊆ I, J.card < I.card ∧ (ends J).card ≤ (ends I).card + U ∧
      (trim H I).card ≤ (trim H J).card + 2*H*((ends I).card+U) + (H+1)*U + L ∧
      Sparse x B H m R T ε J (n+1) (a+1) := by
  let A := C.filter fun l => (b:ℝ)*circleDist (dot k (x l)) < 1/2
  have hA : A ⊆ C := filter_subset ..
  have ha : (C \ A).card ≤ U := by
    have ha' := p.remove (m:=b) (J:=A) he (fun _ hl h₀ => mem_filter.mpr ⟨hl,h₀⟩)
    exact_mod_cast ha'.trans hy
  have hend : (ends A).card ≤ (ends I).card + U :=
    (ends_remove hA).trans (Nat.add_le_add hu' ha)
  have hs : trim H A ⊆ trim H I := (trim_sub ..).trans (hA.trans hc)
  refine ⟨trim H A,hs.trans (trim_sub ..),
    (card_le_card hs).trans_lt (trim_strict hh ⟨j,hj⟩),
    (ends_trim ..).trans hend,?_,?_⟩
  · have h₁ := (trim_cost H C).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left H hu') _)
    have h₂ := (trim_remove H hA).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left (H+1) ha) _)
    have h₃ := (trim_twice H A).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left H hend) _)
    rw [two_mul,add_mul]
    have : H*(ends I).card ≤ H*((ends I).card+U) := Nat.mul_le_mul_left H (by omega)
    omega
  · exact h.adjoin_both_peak s (hs.trans (trim_sub ..)) (p.box k hk) hw hj hl hu
      (fun _ hh' => o.small_run hh' (fun _ hA' => (mem_filter.mp hA').2))

theorem Sparse.moderate_peak (h : Sparse x B H m R T ε I n a)
    (s : SparseBounds d B b v H m R T U ε E) (o : Orbit x b)
    (p : Models S x B) (hh : 0 < H)
    (hk : k ∈ S.modes) (he : S.energy (trim H I) k ≤ E)
    (hw : ∃ l ∈ I, 2*((R:ℝ)*ε) < circleDist (dot k (x l)))
    (hj : j ∈ I) (hl : ε ≤ circleDist (dot k (x j)))
    (hu : (m:ℝ)*circleDist (dot k (x j)) < 1/2) :
    ∃ J ⊆ I, J.card < I.card ∧ (ends J).card ≤ (ends I).card + U ∧
      (trim H I).card ≤ (trim H J).card + 2*H*((ends I).card+U) + (H+1)*U ∧
      Sparse x B H m R T ε J (n+1) (a+1) := by
  simpa only [Nat.add_zero] using h.moderate_on (L:=0) s o p hh hk he s.split
    subset_rfl (ends_trim ..) (Nat.le_refl _) hw hj hl hu

theorem Sparse.moderate (h : Sparse x B H m R T ε I n a)
    (s : SparseBounds d B b v H m R T U ε E) (o : Orbit x b)
    (p : Models S x B) (hv : I.card ≤ v) (hh : 0 < H)
    (hk : k ∈ S.modes) (he : S.energy (trim H I) k ≤ E)
    (hw : 1/8 < variation x I k)
    (hj : j ∈ I) (hl : ε ≤ circleDist (dot k (x j)))
    (hu : (m:ℝ)*circleDist (dot k (x j)) < 1/2) :
    ∃ J ⊆ I, J.card < I.card ∧ (ends J).card ≤ (ends I).card + U ∧
      (trim H I).card ≤ (trim H J).card + 2*H*((ends I).card+U) + (H+1)*U ∧
      Sparse x B H m R T ε J (n+1) (a+1) :=
  h.moderate_peak s o p hh hk he (peak_of_variation hv s.tau s.total hw) hj hl hu

/-- If no moderate phase occurs, retain every small phase. There is
no split and no need to budget for the discarded ends of short runs. -/
theorem Sparse.persistent_on {L f : ℕ} {C : Finset ℕ} {Y : ℝ}
    (h : Sparse x B H m R T ε I n a)
    (s : SparseBounds d B f v H m R T U ε E) (o : Orbit x b)
    (p : Models S x B)
    (hk : k ∈ S.modes) (he : S.energy C k ≤ Y) (hy' : Y ≤ U)
    (hb : b ≤ f) (hc' : C ⊆ trim H I) (hl' : (trim H I).card ≤ C.card + L)
    (hw : ∃ l ∈ I, 2*((R:ℝ)*ε) < circleDist (dot k (x l)))
    (hn : ∀ j ∈ I, ε ≤ circleDist (dot k (x j)) →
      1/2 ≤ (m:ℝ)*circleDist (dot k (x j))) :
    ∃ J ⊆ I, J.card < I.card ∧ (ends J).card ≤ (ends I).card ∧
      (trim H I).card ≤ (trim H J).card + m^2*U + L ∧
      Sparse x B H m R T ε J (n+1) a := by
  let P := fun l => circleDist (dot k (x l)) < ε
  let J := I.filter P
  have hs : J ⊆ I := filter_subset ..
  have hc : ∀ l ∈ J, circleDist (dot k (x l)) ≤ ε :=
    fun _ hl => le_of_lt (mem_filter.mp hl).2
  have hp (l : ℕ) (_ : l ∈ I) (hh : l+1 ∈ I) (hy : P l) : P (l+1) := by
    by_contra hf
    have hu := hn _ hh (not_lt.mp hf)
    apply s.small.not_ge
    exact hu.trans (mul_le_mul_of_nonneg_left ((o.upper_step k l).trans
      (mul_le_mul (by exact_mod_cast hb) (le_of_lt hy) (circleDist_nonneg _) (by positivity))) (by positivity))
  obtain ⟨h₁,h₂⟩ := TwoPrimeWindows.Returns.persistent H hp
  refine ⟨J,hs,?_,card_le_card h₁,?_,h.adjoin_peak s hs (p.box k hk) hw hc⟩
  · apply card_lt_card
    obtain ⟨l,hl,hd⟩ := hw
    refine ⟨hs,fun hb => hd.not_ge ((hc l (hb hl)).trans ?_)⟩
    have hr : (1:ℝ) ≤ R := by exact_mod_cast s.binary
    linarith only [s.tau,le_mul_of_one_le_left s.tau hr]
  · have ha : ((C \ trim H J).card:ℝ) ≤ (m:ℝ)^2*Y := by
      apply p.remove he
      intro l hl hy
      change l ∈ trim H (I.filter P)
      rw [h₂]
      exact mem_filter.mpr ⟨hc' hl,lt_of_not_ge (fun hn' => hy.not_ge
        (hn l (trim_sub _ _ (hc' hl)) hn'))⟩
    have hb' : (C \ trim H J).card ≤ m^2*U := by
      exact_mod_cast ha.trans (mul_le_mul_of_nonneg_left hy' (sq_nonneg _))
    have hm : C.card ≤ (C \ trim H J).card + (trim H J).card := by
      apply le_trans _ (card_union_le ..)
      apply card_le_card
      intro i hi
      by_cases hh : i ∈ trim H J
      · exact mem_union_right _ hh
      exact mem_union_left _ (mem_sdiff.mpr ⟨hi,hh⟩)
    omega

theorem Sparse.persistent_peak (h : Sparse x B H m R T ε I n a)
    (s : SparseBounds d B b v H m R T U ε E) (o : Orbit x b)
    (p : Models S x B)
    (hk : k ∈ S.modes) (he : S.energy (trim H I) k ≤ E)
    (hw : ∃ l ∈ I, 2*((R:ℝ)*ε) < circleDist (dot k (x l)))
    (hn : ∀ j ∈ I, ε ≤ circleDist (dot k (x j)) →
      1/2 ≤ (m:ℝ)*circleDist (dot k (x j))) :
    ∃ J ⊆ I, J.card < I.card ∧ (ends J).card ≤ (ends I).card ∧
      (trim H I).card ≤ (trim H J).card + m^2*U ∧
      Sparse x B H m R T ε J (n+1) a := by
  simpa only [Nat.add_zero] using h.persistent_on (L:=0) s o p hk he s.cheap
    le_rfl subset_rfl (Nat.le_refl _) hw hn

theorem Sparse.persistent (h : Sparse x B H m R T ε I n a)
    (s : SparseBounds d B b v H m R T U ε E) (o : Orbit x b)
    (p : Models S x B) (hv : I.card ≤ v)
    (hk : k ∈ S.modes) (he : S.energy (trim H I) k ≤ E)
    (hw : 1/8 < variation x I k)
    (hn : ∀ j ∈ I, ε ≤ circleDist (dot k (x j)) →
      1/2 ≤ (m:ℝ)*circleDist (dot k (x j))) :
    ∃ J ⊆ I, J.card < I.card ∧ (ends J).card ≤ (ends I).card ∧
      (trim H I).card ≤ (trim H J).card + m^2*U ∧
      Sparse x B H m R T ε J (n+1) a :=
  h.persistent_peak s o p hk he (peak_of_variation hv s.tau s.total hw) hn

end
end TwoPrimeWindows.Returns
