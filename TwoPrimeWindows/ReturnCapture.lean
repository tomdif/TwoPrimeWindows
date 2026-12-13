module
public import TwoPrimeWindows.ReturnSparse

/-!
# Total phase variation on long intervals

A large variation still produces a detectable phase if the number of
runs is bounded. On the full interval, energy controls variation, so
a uniform phase bound controls the sum of the squared phases as well.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

variable {d n b B : ℕ} {I V : Finset ℕ} {x : ℕ → Fin d → ℝ}
    {k : Frequency d} {S : Spectrum (Frequency d)} {τ : ℝ}

/-- Add the doubling inequalities off the right endpoints.
The sum over the immediate successors is bounded by the full sum. -/
lemma variation_ends {g : ℕ → ℝ} (hg : ∀ j, 0 ≤ g j)
    (h : ∀ j ∈ I, 2*circleDist (dot k (x j)) ≤ circleDist (dot k (x (j+1))) + g j) :
    variation x I k ≤ 2*variation x (ends I) k + ∑ j ∈ I, g j := by
  let J := I \ ends I
  have hs : J ⊆ I := sdiff_subset
  have ht : J.image (fun j => j+1) ⊆ I := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
    exact by_contra fun he => hn (mem_ends.mpr ⟨hj,he⟩)
  have hu := variation_mono (k:=k) ht x
  unfold variation at hu
  rw [sum_image (by intro i _ j _ he; exact Nat.add_right_cancel he)] at hu
  have hw := sum_le_sum (s:=J) (fun j hj => h j (hs hj))
  rw [sum_add_distrib,← mul_sum] at hw
  have he : variation x J k + variation x (ends I) k = variation x I k :=
    sum_sdiff (show ends I ⊆ I from filter_subset ..)
  have hc : ∑ j ∈ J, g j ≤ ∑ j ∈ I, g j :=
    sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => hg j)
  unfold variation at he ⊢
  linarith only [hu,hw,he,hc]

lemma variation_const (hc : ∀ j ∈ I, circleDist (dot k (x j)) ≤ τ) :
    variation x I k ≤ (I.card:ℝ)*τ := by
  apply (sum_le_sum hc).trans
  rw [sum_const,nsmul_eq_mul]

namespace Orbit
variable (o : Orbit x b)
include o

lemma peak_ends {c : ℝ} (hp : 2*(b:ℝ)*c < 1)
    (he : 2*(ends I).card*c ≤ (1/8:ℝ)) (hv : 1/8 < variation x I k) :
    ∃ j ∈ I, c < circleDist (dot k (x j)) := by
  by_contra! ht
  have h (j : ℕ) (hj : j ∈ I) :
      2*circleDist (dot k (x j)) ≤ circleDist (dot k (x (j+1))) + 0 := by
    rw [mul_comm,add_zero]
    exact o.small_step ((mul_le_mul_of_nonneg_left (ht j hj) (by positivity)).trans_lt hp)
  have hs := variation_ends (g:=fun _ => 0) (fun _ => le_rfl) h
  rw [sum_const_zero] at hs
  have hu := variation_const (I:=ends I) (fun j hj => ht j (mem_ends.mp hj).1)
  linarith only [hs,hu,hv,he]

lemma energy_step (m : Models S x B) (k : Frequency d) (j : ℕ) :
    2*circleDist (dot k (x j)) ≤
      circleDist (dot k (x (j+1))) + (b:ℝ)^2 * S.signal k j := by
  rcases lt_or_ge (2*(b:ℝ)*circleDist (dot k (x j))) 1 with h|h
  · rw [mul_comm]
    exact (o.small_step h).trans (le_add_of_nonneg_right
      (mul_nonneg (sq_nonneg _) (S.range k j).1))
  have hu := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h 2
  have hl := mul_le_mul_of_nonneg_left (m.lower k j) (sq_nonneg (b:ℝ))
  linarith only [hu,hl,circleDist_max (dot k (x j)),circleDist_nonneg (dot k (x (j+1)))]

theorem total_variation (m : Models S x B) (k : Frequency d) (n : ℕ) :
    variation x (range n) k ≤ 1 + (b:ℝ)^2 * S.energy (range n) k := by
  have h := variation_ends (I:=range n)
    (fun j => mul_nonneg (sq_nonneg (b:ℝ)) (S.range k j).1)
    (fun j _ => o.energy_step m k j)
  rw [← mul_sum] at h
  have he : ((ends (range n)).card:ℝ) ≤ 1 := by exact_mod_cast ends_range n
  have hu := variation_const (I:=ends (range n)) (fun j _ => circleDist_max (dot k (x j)))
  unfold Spectrum.energy
  linarith only [h,he,hu]

theorem small_energy (m : Models S x B) (hs : I ⊆ range n) (ht : 0 ≤ τ)
    (hc : ∀ j ∈ I, circleDist (dot k (x j)) ≤ τ) :
    S.energy I k ≤ 16*τ*(1+(b:ℝ)^2 * S.energy (range n) k) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((variation_mono hs x k).trans (o.total_variation m k n)) (by positivity : 0 ≤ 16*τ))
  rw [variation,mul_sum]
  apply sum_le_sum
  intro j hj
  apply (m.upper ..).trans
  rw [sq,← mul_assoc]
  gcongr
  · exact circleDist_nonneg _
  exact hc j hj

end Orbit

variable {R Z Y : ℕ} {W : Finset ℕ}

/-- It is enough that every nonempty subset has one witness to a
large phase at low energy on that subset. This allows different
witnesses to become expensive at different times. -/
theorem capture_bound (m : Models S x B)
    (hr : 0 < R) (hz : 0 < Z)
    (hb : (2*(R*1*B)+1)^d < (1+1)^R)
    (ht : 2*((R:ℝ)*(1/Z)) ≤ τ) (V : Finset ℕ)
    (h : ∀ I ⊆ V, I.Nonempty → ∃ k ∈ S.modes, S.energy I k ≤ Y ∧
      ∃ j ∈ I, τ < circleDist (dot k (x j))) :
    V.card ≤ R*(Z^2*Y) := by
  classical
  let F := fun c : ℕ => ∃ I ⊆ V, I.card = c ∧ ∃ n < R,
    Packed x B I 1 (1/Z) n ∧ (V \ I).card ≤ n*(Z^2*Y)
  have h0 : ∃ c, F c := ⟨V.card,V,subset_rfl,rfl,0,hr,.start,by simp⟩
  obtain ⟨I,hi,he,n,hn,hp,hc⟩ := Nat.find_spec h0
  rcases I.eq_empty_or_nonempty with hI|hI
  · rw [hI,sdiff_empty] at hc
    exact hc.trans (Nat.mul_le_mul_right _ hn.le)
  obtain ⟨k,hk,hy,j,hji,hh⟩ := h I hi hI
  let J := I.filter fun l => (Z:ℝ)*circleDist (dot k (x l)) < 1/2
  have hs : J ⊆ I := filter_subset ..
  have ht' (l : ℕ) (hl : l ∈ J) : circleDist (dot k (x l)) ≤ 1/(Z:ℝ) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact le_trans (le_of_lt (mem_filter.mp hl).2) (by norm_num : (1:ℝ)/2 ≤ 1)
  have hj' : j ∉ J := by
    intro hJ
    apply hh.not_ge
    have hR : (1:ℝ) ≤ R := by exact_mod_cast hr
    apply (ht' j hJ).trans
    apply le_trans _ ht
    linarith only [le_mul_of_one_le_left (show 0 ≤ 1/(Z:ℝ) by positivity) hR,
      show 0 ≤ 1/(Z:ℝ) by positivity]
  have hlt := card_lt_card (show J ⊂ I from ⟨hs,fun e => hj' (e hji)⟩)
  have h' := hp.binary_peak hn.le (by positivity) hs (m.box k hk)
    ⟨j,hji,ht.trans_lt hh⟩ ht'
  have hn' : n+1 < R := by
    have hu := h'.bound
    by_contra hf
    rw [show n+1=R by omega] at hu
    exact hb.not_ge hu
  exfalso
  refine Nat.find_min h0 (hlt.trans_eq he) ⟨J,hs.trans hi,rfl,n+1,hn',h',?_⟩
  have hd : (I \ J).card ≤ Z^2*Y := by
    exact_mod_cast m.remove (m:=Z) (J:=J) hy
      (fun _ hl hh => mem_filter.mpr ⟨hl,hh⟩)
  rw [card_sdiff_of_subset hi] at hc
  rw [card_sdiff_of_subset hs] at hd
  rw [card_sdiff_of_subset (hs.trans hi),Nat.succ_mul]
  omega

theorem capture_phases (m : Models S x B)
    (hr : 0 < R) (hz : 0 < Z)
    (hb : (2*(R*1*B)+1)^d < (1+1)^R)
    (ht : 2*((R:ℝ)*(1/Z)) ≤ τ) (V : Finset ℕ) :
    ∃ W ⊆ V, W.card ≤ R*(Z^2*Y) ∧
      ∀ k ∈ S.modes, S.energy V k ≤ Y →
        ∀ j ∈ V \ W, circleDist (dot k (x j)) ≤ τ := by
  classical
  let W := V.filter fun j => ∃ k ∈ S.modes, S.energy V k ≤ Y ∧ τ < circleDist (dot k (x j))
  have hw : W ⊆ V := filter_subset ..
  refine ⟨W,hw,capture_bound m hr hz hb ht W ?_,?_⟩
  · rintro I hi ⟨j,hj⟩
    obtain ⟨_,k,hk,he,hh⟩ := mem_filter.mp (hi hj)
    exact ⟨k,hk,(S.energy_mono (hi.trans hw) k).trans he,j,hj,hh⟩
  intro k hk he j hj
  obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
  exact le_of_not_gt fun hh => hn (mem_filter.mpr ⟨hj,k,hk,he,hh⟩)

/-- One common alphabet captures all prefixes. Choose the latest
remaining position. Its witness still has low energy on the whole
remaining set, even if its energy grows later. -/
theorem capture_prefixes (m : Models S x B)
    (hr : 0 < R) (hz : 0 < Z)
    (hb : (2*(R*1*B)+1)^d < (1+1)^R)
    (ht : 2*((R:ℝ)*(1/Z)) ≤ τ) (N : ℕ) :
    ∃ W ⊆ range N, W.card ≤ R*(Z^2*Y) ∧
      ∀ n ≤ N, ∀ k ∈ S.modes, S.energy (range n) k ≤ Y →
        ∀ j ∈ range n \ W, circleDist (dot k (x j)) ≤ τ := by
  classical
  let W := (range N).filter fun j => ∃ k ∈ S.modes,
    S.energy (range (j+1)) k ≤ Y ∧ τ < circleDist (dot k (x j))
  refine ⟨W,filter_subset ..,capture_bound m hr hz hb ht W ?_,?_⟩
  · intro I hi hI
    let j := I.max' hI
    have hj := I.max'_mem hI
    obtain ⟨_,k,hk,he,hh⟩ := mem_filter.mp (hi hj)
    have hu : I ⊆ range (j+1) :=
      fun l hl => mem_range.mpr (Nat.lt_succ_of_le (I.le_max' l hl))
    exact ⟨k,hk,(S.energy_mono hu k).trans he,j,hj,hh⟩
  intro n hn k hk he j hj
  obtain ⟨hj,hw⟩ := mem_sdiff.mp hj
  have hs : range (j+1) ⊆ range n := range_mono (mem_range.mp hj)
  exact le_of_not_gt fun hh => hw (mem_filter.mpr ⟨range_mono hn hj,k,hk,
    (S.energy_mono hs k).trans he,hh⟩)

/-- All carries in a low-energy mode are inside W, and outside W
the total signal of that mode is at most 1/256. -/
structure Captured (S : Spectrum (Frequency d)) (x : ℕ → Fin d → ℝ)
    (b Y : ℕ) (V W : Finset ℕ) : Prop where
  small : ∀ k ∈ S.modes, S.energy V k ≤ Y →
    ∀ j ∈ V \ W, 2*(b:ℝ)*circleDist (dot k (x j)) < 1
  tail : ∀ k ∈ S.modes, S.energy V k ≤ Y → S.energy (V \ W) k ≤ 1/256

theorem Orbit.capture_all (o : Orbit x b) (m : Models S x B)
    (hr : 0 < R) (hz : 0 < Z)
    (hb : (2*(R*1*B)+1)^d < (1+1)^R)
    (ht : 2*((R:ℝ)*(1/Z)) ≤ τ) (hs : 2*(b:ℝ)*τ < 1)
    (hy : 16*τ*(1+(b:ℝ)^2*Y) ≤ 1/256) (N : ℕ) :
    ∃ W, W.card ≤ R*(Z^2*Y) ∧ ∀ n ≤ N, Captured S x b Y (range n) W := by
  obtain ⟨W,_,hc,hfull⟩ := capture_prefixes (Y:=Y) m hr hz hb ht N
  refine ⟨W,hc,fun n hn => ⟨?_,?_⟩⟩ <;> have hh := hfull n hn
  · intro k hk he j hj
    exact (mul_le_mul_of_nonneg_left (hh k hk he j hj) (by positivity)).trans_lt hs
  · intro k hk he
    have ht' : 0 ≤ τ := le_trans (by positivity) ht
    apply (o.small_energy m sdiff_subset ht' (hh k hk he)).trans
    apply le_trans _ hy
    gcongr

theorem Orbit.capture (o : Orbit x b) (m : Models S x B)
    (hr : 0 < R) (hz : 0 < Z)
    (hb : (2*(R*1*B)+1)^d < (1+1)^R)
    (ht : 2*((R:ℝ)*(1/Z)) ≤ τ) (hs : 2*(b:ℝ)*τ < 1)
    (hy : 16*τ*(1+(b:ℝ)^2*Y) ≤ 1/256) (n : ℕ) :
    ∃ W, W.card ≤ R*(Z^2*Y) ∧ Captured S x b Y (range n) W := by
  obtain ⟨W,hc,hh⟩ := o.capture_all m hr hz hb ht hs hy n
  exact ⟨W,hc,hh n le_rfl⟩

end
end TwoPrimeWindows.Returns
