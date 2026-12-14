module
public import TwoPrimeWindows.RegisterSpan

/-!
# Shortening unit-weighted relations in a finite abelian p-group

First reserve columns generating the p-multiples. Outside this reserve
write the remaining sum on a small spanning set. Every unwanted
coefficient divisible by p can be absorbed into the reserved columns.
An empty reserve is replaced by one column to retain a nonempty sum.
-/
@[expose] public section
noncomputable section
namespace LocalTransfer.Dyadic.Profile.Registers

open Finset
open scoped Classical

variable {G : Type*} [AddCommGroup G] {ι : Type*}
  {S M B T : Finset ι} {x : ι → G} {p d t e : ℕ}

def multiples (p : ℕ) (G : Type*) [AddCommGroup G] : AddSubgroup G :=
  (nsmulAddMonoidHom (α := G) p).range

theorem combine_mul (S : Finset ι) (x : ι → G) (p : ℕ) (z : ι → ℤ) :
    combine S (fun i => p • x i) z = p • combine S x z := by
  let F := nsmulAddMonoidHom (α := G) p
  change (∑ i ∈ S, z i • F (x i)) = F (∑ i ∈ S, z i • x i)
  rw [map_sum]
  exact sum_congr rfl fun _ _ => (map_zsmul _ _ _).symm

lemma reserve [Finite G] (hp : p.Prime) (hexp : ∀ y : G, p^e • y = 0)
    (hS : S.Nonempty) (hc : killed p (multiples p G) ≤ p^t) (x : ι → G) :
    ∃ M ⊆ S, M.Nonempty ∧ M.card ≤ max 1 t ∧
      (combine M (fun i => p • x i)).range = (combine S (fun i => p • x i)).range := by
  have hs : (combine S (fun i => p • x i)).range ≤ multiples p G := by
    rintro _ ⟨z,rfl⟩
    exact ⟨combine S x z,(combine_mul S x p z).symm⟩
  obtain ⟨T,ht,hd,he⟩ := spanning hp hexp hs hc
  rcases T.eq_empty_or_nonempty with he'|hne
  · obtain ⟨i,hi⟩ := hS
    refine ⟨{i},singleton_subset_iff.mpr hi,singleton_nonempty _,by simp,?_⟩
    exact le_antisymm (combine_mono (singleton_subset_iff.mpr hi) _)
      (he.ge.trans (combine_mono (by simp [he']) _))
  · exact ⟨T,ht,hne,hd.trans (le_max_right ..),he⟩

/-- A discarded block with all coefficients divisible by p can be moved
onto M by adding multiples of p there. -/
lemma absorb (ht : T ⊆ S) (z : ι → ℤ) (hz : ∀ i ∈ T, (p : ℤ) ∣ z i)
    (hm : (combine M (fun i => p • x i)).range = (combine S (fun i => p • x i)).range) :
    ∃ r : ι → ℤ, combine T x z = combine M (fun i => p • x i) r := by
  have hh : combine T x z ∈ (combine T (fun i => p • x i)).range := by
    refine ⟨fun i => z i / (p:ℤ),?_⟩
    apply sum_congr rfl
    intro i hi
    change (z i / (p:ℤ)) • p • x i = z i • x i
    rw [← Nat.cast_smul_eq_nsmul ℤ,← mul_smul,Int.ediv_mul_cancel (hz i hi)]
  obtain ⟨r,hr⟩ := AddMonoidHom.mem_range.mp (hm.ge (combine_mono ht _ hh))
  exact ⟨r,hr.symm⟩

lemma unit_add (hp : p.Prime) (r : ℤ) : ¬ (p : ℤ) ∣ 1 + r*p := by
  intro h
  have hd : (p : ℤ) ∣ 1 := by
    obtain ⟨k,hk⟩ := h
    exact ⟨k-r,by linarith only [hk]⟩
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hd)

private lemma assemble (hp : p.Prime) (hb : B ⊆ S \ M)
    (hr : (combine M (fun i => p • x i)).range = (combine S (fun i => p • x i)).range)
    (z : ι → ℤ) (hz : (∑ i ∈ M, x i) + combine B x z = 0) :
    ∃ T ⊆ B, ∃ w : ι → ℤ, (∀ i ∈ M ∪ T, ¬ (p : ℤ) ∣ w i) ∧
      combine (M ∪ T) x w = 0 := by
  let T := B.filter (fun i => ¬ (p : ℤ) ∣ z i)
  have ht : T ⊆ B := filter_subset ..
  have hu (i : ι) (hi : i ∈ B \ T) : (p : ℤ) ∣ z i := by
    obtain ⟨hi,hni⟩ := mem_sdiff.mp hi
    exact of_not_not fun hn => hni (mem_filter.mpr ⟨hi,hn⟩)
  have hsub : B \ T ⊆ S := sdiff_subset.trans (hb.trans sdiff_subset)
  obtain ⟨r,hrr⟩ := absorb hsub z hu hr
  have hd : Disjoint M T := disjoint_left.mpr fun _ hi hj =>
    (mem_sdiff.mp (hb (ht hj))).2 hi
  let w : ι → ℤ := fun i => if i ∈ M then 1 + r i*p else z i
  refine ⟨T,ht,w,?_,?_⟩
  · intro i hi
    rcases mem_union.mp hi with h|h
    · simp only [w,h,↓reduceIte]
      exact unit_add hp _
    · simp only [w,disjoint_left.mp hd.symm h,↓reduceIte]
      exact (mem_filter.mp h).2
  · have hM : combine M x w = (∑ i ∈ M, x i) + combine M (fun i => p • x i) r := by
      rw [combine_apply, combine_apply,← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      simp only [w,hi,↓reduceIte,add_smul,one_smul,mul_smul,Nat.cast_smul_eq_nsmul]
    have hT : combine T x w = combine T x z := by
      apply sum_congr rfl
      exact fun i hi => by simp [w,disjoint_left.mp hd.symm hi]
    have hu' : combine (B \ T) x z + combine T x z = combine B x z :=
      sum_sdiff ht
    have hu'' : combine (M ∪ T) x w = combine M x w + combine T x w :=
      sum_union hd
    rw [hu'',hM,hT,← hrr,add_assoc,hu',hz]

/-- A cancelling list contains a nonempty unit-weighted subrelation
of length at most d + max(1,t). The two ranks are read from p-torsion
in the original group and in its subgroup of p-multiples. -/
theorem shorten [Finite G] (hp : p.Prime) (hexp : ∀ y : G, p^e • y = 0)
    (hd : killed p (⊤ : AddSubgroup G) ≤ p^d)
    (ht : killed p (multiples p G) ≤ p^t)
    (hS : S.Nonempty) (hs : ∑ i ∈ S, x i = 0) :
    ∃ U ⊆ S, U.Nonempty ∧ U.card ≤ d + max 1 t ∧
      ∃ w : ι → ℤ, (∀ i ∈ U, ¬ (p : ℤ) ∣ w i) ∧ combine U x w = 0 := by
  obtain ⟨M,hm,hn,hmc,hr⟩ := reserve hp hexp hS ht x
  obtain ⟨B,hb,hbc,he⟩ := spanning hp hexp
    (le_top : (combine (S \ M) x).range ≤ ⊤) hd
  have hu : (∑ i ∈ S \ M, x i) ∈ (combine B x).range := by
    rw [he]
    exact ⟨fun _ => 1,by simp [combine_apply]⟩
  obtain ⟨z,hz⟩ := AddMonoidHom.mem_range.mp hu
  have hs' : (∑ i ∈ M, x i) + combine B x z = 0 := by
    rw [hz,add_comm,sum_sdiff hm,hs]
  obtain ⟨T,hT,w,hw,hh⟩ := assemble hp hb hr z hs'
  exact ⟨M ∪ T,union_subset hm (hT.trans (hb.trans sdiff_subset)),
    hn.mono subset_union_left,
    (card_union_le ..).trans (by have := card_le_card hT; omega),w,hw,hh⟩

end LocalTransfer.Dyadic.Profile.Registers
