module
public import TwoPrimeWindows.FactorPrior

/-!
# Fixed-length cost with a constant error

Either a short choice of marks and predecessors already has large
weight, or there is room to reserve successors and a smaller number
of extra predecessors. The two counts yield the second term.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

variable {b l h m : ℕ} {A : Finset ℕ} {x : ℕ → Fin 1 → ℝ}

lemma fixedCenter_floor (hl : 2 ≤ l) : 2*baseline b ≤ fixedCenter l b :=
  le_add_of_nonneg_right (div_nonneg (mul_nonneg (sub_nonneg.mpr (ratio_one hl))
    (Nat.cast_nonneg _)) (by norm_num))

namespace Weights

variable (w : Weights b) {ρ C : ℝ}

lemma reserve_prior (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 2) (m : ℕ) :
    ∃ D ⊆ w.before m, (D.card:ℝ) ≤ (ρ-1)*(∑ i ∈ w.before m, w.value i) + 1 ∧
      (ρ-1)*(∑ i ∈ w.before m, w.value i) ≤ ∑ i ∈ D, w.nextWeight i := by
  let s := ∑ i ∈ w.before m, w.value i
  have hs : 0 ≤ s := sum_nonneg (fun i _ => w.nonneg i)
  have hx : s ≤ ((w.before m).card:ℝ) := by
    simpa using sum_le_sum (s:=w.before m)
      (fun _ hi => (w.mem_openSlots.mp (w.before_open m hi)).2.2.2.le)
  have ht : (ρ-1)*s ≤ ((w.before m).card:ℝ) :=
    (mul_le_of_le_one_left hs (by linarith only [hρ'])).trans hx
  obtain ⟨D,hd,hc⟩ := exists_subset_card_eq (Nat.ceil_le.mpr ht)
  refine ⟨D,hd,?_,?_⟩
  · rw [hc]
    exact (Nat.ceil_lt_add_one (mul_nonneg (sub_nonneg.mpr hρ) hs)).le
  · have hh := sum_le_sum (s:=D) (fun i hi => (w.mem_marks.mp (w.before_mark (hd hi))).2)
    rw [sum_const,nsmul_eq_mul,mul_one,hc] at hh
    exact le_trans (Nat.le_ceil _) hh

lemma capped_choice (hb : 5 ≤ b) (hs : w.Separated) (hp : w.PriorBound)
    (r : Rate w.a ρ C) (hc : w.Capped m) :
    ∃ Q ⊆ range (m+1), (Q.card:ℝ) ≤ 2*baseline b+(ρ-1)*b/3+13 ∧
      w.light (m+1) Q (unitScale b/3) := by
  have hq := w.capped_count hb hs hp hc
  have ht := w.capped_sum hc hq
  have he := w.capped_weight hb hs m
  have hh := cost_bound hb r.one r.two
    (le_trans (by exact_mod_cast hq) (quota_le hb)) he
  obtain ⟨D,hd,hcd,hm⟩ := w.reserve_prior r.one r.two m
  have hu : ∑ i ∈ range (m+1) \ w.mask m D, w.nextWeight i ≤ unitScale b/3+2 := by
    linarith only [w.mask_outside r hd,hm,ht,w.before_total m]
  have hk : ((w.marks m).card:ℝ) ≤ unitScale b/3 := by
    linarith only [ht,w.marks_mass m,sum_nonneg (s:=w.before m) fun i _ => w.nonneg i]
  obtain ⟨Q,hQ,_,hqc,hlo⟩ := w.adjust_mask (target_size hb).1 hd hk hu
  refine ⟨Q,hQ,?_,hlo⟩
  have h₁ := w.mask_fee m D
  rw [w.fee_eq] at h₁
  have h₂ : (Q.card:ℝ) ≤ ((w.mask m D).card:ℝ)+5 := by exact_mod_cast hqc
  linarith only [h₁,h₂,hcd,hh,mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr r.one)]

end Weights

theorem fixed_upper_rate {ρ C : ℝ} (hb : 5 ≤ b) (o : Orbit x b)
    (r : Weights.Rate o.scale ρ C) (n : ℕ) :
    ∃ P ⊆ range n, (P.card:ℝ) ≤ 2*baseline b+(ρ-1)*b/3+13 ∧ Robust x b n P := by
  have ht : 0 ≤ (ρ-1)*b/3 :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr r.one) (Nat.cast_nonneg _)) (by norm_num)
  cases n with
  | zero =>
    refine ⟨∅,empty_subset _,?_,correct o (Or.inl ?_)⟩
    · rw [card_empty,Nat.cast_zero]
      linarith only [ht,base_nonneg hb]
    simp [Weights.light]
    linarith only [(target_size hb).1]
  | succ m =>
    by_cases hc : (weights o).Capped m
    · have hs : (weights o).Separated := fun _ => isolated o hb
      obtain ⟨Q,hq,he,hl⟩ := (weights o).capped_choice hb hs (priorBound hb o) r hc
      exact ⟨Q,hq,he,correct o (Or.inl hl)⟩
    unfold Weights.Capped at hc
    push Not at hc
    obtain ⟨P,hp,hc,hm⟩ := hc
    refine ⟨P,hp,?_,correct o (Or.inr ?_)⟩
    · have he : (P.card:ℝ) ≤ quota b + (1:ℝ) := by exact_mod_cast hc
      linarith only [he,ht,quota_le hb]
    · rwa [Weights.heavy,inter_eq_left.mpr hp]

theorem fixed_upper_accurate (hb : 5 ≤ b) (s : Alphabet A l h b)
    (o : Orbit x b) (ha : ∀ j, o.scale j ∈ A) (n : ℕ) :
    ∃ P ⊆ range n, (P.card:ℝ) ≤ fixedCenter l b+13 ∧ Robust x b n P :=
  fixed_upper_rate hb o (s.coefficient o ha) n

end Factor.Scalar

end
end TwoPrimeWindows.Returns
