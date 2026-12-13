module
public import TwoPrimeWindows.FactorLower

/-!
# A sharper obstruction at the end of a period

Separate the contributions of the two final positions from the
smaller ones. When the small positions can cover one large step,
the allowed overshoot in the obstruction drops to one.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

namespace Cycle

variable (c : Cycle)

variable {P : Finset ℕ} {n : ℕ}

def smallLoss (n : ℕ) (P : Finset ℕ) :=
  ∑ i ∈ range (n*c.N) \ P, c.earlyLoss (c.index i)

lemma fine (hc : Endpoints c.x (n*c.N) P) (hs : c.take n P ≤ c.K-1) :
    c.leave n P < c.K ∨ c.smallLoss n P < c.b := by
  by_contra! hn
  let U := range (n*c.N) \ P
  let S := U.filter fun i => c.index i ≤ c.L
  have ht : 0 < c.K-c.b := by unfold K; nlinarith only [c.blo,c.eta_le]
  have hh : (c.b:ℝ) ≤ ∑ i ∈ S, c.loss (c.index i) := by
    rw [show S = U.filter (fun i => c.index i ≤ c.L) from rfl,sum_filter]
    exact hn.2
  have he : ∀ i ∈ S, c.loss (c.index i) ≤ 1 := by
    intro i hi
    have h := c.early_le (c.index i)
    simpa [earlyLoss,tall,(mem_filter.mp hi).2] using h
  obtain ⟨W,hw,h₀,h₁⟩ := reach_fine c.bpos.le ht
    (show S ⊆ U from filter_subset ..) he (fun _ _ => c.loss_le _) hh hn.1
  exact h₁.not_gt (c.gain_ok.forbid c.loss_ok c.zpos c.target
    (fun _ => c.gain_nonneg _) hc hs W hw h₀)

lemma first_gain (n : ℕ) (hn : n ≤ c.L+1) :
    ∑ i ∈ range n, c.gain i = ∑ i ∈ range n, (c.l:ℝ)^i*c.η := by
  exact sum_congr rfl fun i hi => by
    have := mem_range.mp hi
    rw [gain,ite_eq_left (by omega)]

lemma gain_all : ∑ i ∈ range c.N, c.gain i = c.D + 2*c.η := by
  rw [N,sum_range_succ,sum_range_succ,c.first_gain _ le_rfl,sum_range_succ',c.geometric,c.top]
  simp [gain,D]
  ring

lemma take_max (n : ℕ) (P : Finset ℕ) : c.take n P ≤ n*(c.D + 2*c.η) := by
  have hs := sum_le_sum_of_subset_of_nonneg
    (show range (n*c.N) ∩ P ⊆ range (n*c.N) from inter_subset_left)
    (f:=fun i => c.gain (c.index i)) (fun i _ _ => c.gain_nonneg _)
  rwa [c.blocks,c.gain_all] at hs

lemma gap (n : ℕ) (P : Finset ℕ) :
    n*c.D - c.low P ≤ c.smallLoss n P := by
  have hh := c.split_sum n P c.earlyLoss
  rw [c.sum_earlyLoss] at hh
  have hs := sum_le_sum (s:=range (n*c.N) ∩ P) fun i _ => c.early_le (c.index i)
  have hu := hs.trans (c.low_mono inter_subset_right)
  unfold smallLoss
  linarith only [hh,hu]

def missing (n : ℕ) (P : Finset ℕ) := max (2*(n:ℝ)-c.high P) 0

lemma missing_le (n : ℕ) (P : Finset ℕ) :
    c.missing n P ≤ c.high (range (n*c.N) \ P) := by
  have he := c.split_sum n P c.tall
  rw [c.sum_tall] at he
  change c.high _ + c.high _ = _ at he
  have hs := c.high_mono (show range (n*c.N) ∩ P ⊆ P from inter_subset_right)
  exact max_le (by linarith only [he,hs]) (c.high_nonneg _)

lemma gap_total (n : ℕ) (P : Finset ℕ) :
    n*c.D - c.low P + c.b*c.missing n P ≤ c.leave n P := by
  rw [c.leave_eq]
  exact add_le_add (c.gap n P) (mul_le_mul_of_nonneg_left (c.missing_le _ _) c.bpos.le)

def targetSize := (c.b:ℝ)^2/3

lemma K_le : c.K ≤ c.targetSize := by unfold K targetSize; linarith only [c.eta_pos]

lemma K_ge : c.targetSize - 1/6 ≤ c.K := by unfold K targetSize; linarith only [c.eta_le]

lemma tall_before (n : ℕ) (P : Finset ℕ) :
    2*(n:ℝ) - c.missing n P ≤ c.high P :=
  sub_le_comm.mp (le_max_left ..)

lemma gain_crossing (hl : c.b^2 ≤ c.l^c.L) (hn : n < c.b^2)
    (ht : c.K-1 < c.take (n+1) P) :
    c.h*(c.targetSize-3-n) ≤ c.low P := by
  have he := ht.trans_le (c.take_le _ _)
  have hh := c.eta_budget (n:=n+1) hl hn
  push_cast at he hh
  have h : c.targetSize-3-n ≤ 1/(c.h:ℝ)*c.low P := by
    linarith only [he,hh,c.K_ge]
  have hu := mul_le_mul_of_nonneg_left h c.hpos.le
  rwa [← mul_assoc,mul_one_div_cancel c.hpos.ne',one_mul] at hu

lemma loss_before (hl : c.b^2 ≤ c.l^c.L) (hn : n ≤ c.b^2) :
    (1 + ratio c.l*(1/(c.h:ℝ)))*n - 1 ≤ n*c.D := by
  have hh := mul_le_mul (c.eta_budget hl hn) (ratio_two c.lo)
    (zero_le_one.trans (ratio_one c.lo)) (by norm_num)
  unfold D
  linarith only [hh]

lemma fine_cross {T : ℝ} (ht : 0 ≤ T) (he : T < c.take n P) :
    ∃ i < n, c.take i P ≤ T ∧ T < c.take (i+1) P := by
  induction n with
  | zero =>
    have hh : c.take 0 P = 0 := by simp [take]
    exact (ht.not_gt (hh ▸ he)).elim
  | succ n ih =>
    rcases le_or_gt (c.take n P) T with h|h
    · exact ⟨n,Nat.lt_succ_self _,h,he⟩
    obtain ⟨j,hj,hh⟩ := ih h
    exact ⟨j,by omega,hh⟩

lemma D_lo : 1 ≤ c.D := by
  have hh := c.ramp (Nat.zero_le _)
  rw [pow_zero,one_mul] at hh
  exact le_add_of_nonneg_right
    (mul_nonneg (zero_le_one.trans (ratio_one c.lo)) (sub_nonneg.mpr hh))

lemma D_hi (hh : 3 ≤ c.h) : c.D ≤ 5/3 := by
  have hp : (3:ℝ) ≤ c.h := by exact_mod_cast hh
  have ht : 1/(c.h:ℝ)-c.η ≤ 1/3 :=
    (sub_le_self _ c.eta_pos.le).trans (one_div_le_one_div_of_le (by norm_num) hp)
  have hr := mul_le_mul_of_nonneg_left ht (zero_le_one.trans (ratio_one c.lo))
  unfold D
  linarith only [hr,ratio_two c.lo]

lemma take_control (hl : c.b^2 ≤ c.l^c.L) (hn : n ≤ c.b^2) (P : Finset ℕ) :
    c.take n P ≤ n*c.D+1 := by
  linarith only [c.take_max n P,c.eta_budget hl hn]

/-- Find a usable prefix before the crossing with slack a. The final
period itself works if no crossing ever occurs. -/
lemma frontier {a : ℝ} (hl : c.b^2 ≤ c.l^c.L) (hh : 3 ≤ c.h)
    (ha : 0 ≤ a) (hk : 0 ≤ c.K-a) (P : Finset ℕ) :
    ∃ n ≤ c.b^2, c.take n P ≤ c.K-a ∧ c.targetSize-a-3 ≤ n*c.D ∧
      (n = c.b^2 ∨ c.K-a < c.take (n+1) P) := by
  rcases le_or_gt (c.take (c.b^2) P) (c.K-a) with h|h
  · refine ⟨_,le_rfl,h,?_,Or.inl rfl⟩
    push_cast
    unfold targetSize
    linarith only [ha,le_mul_of_one_le_right (sq_nonneg (c.b:ℝ)) c.D_lo,sq_nonneg (c.b:ℝ)]
  obtain ⟨i,hi,ht,he⟩ := c.fine_cross hk h
  refine ⟨i,hi.le,ht,?_,Or.inr he⟩
  have hu := he.trans_le (c.take_control (n:=i+1) hl hi P)
  push_cast at hu
  linarith only [hu,c.D_hi hh,c.K_ge]

/-- Only one small position per period can contribute more than
one third in the exterior units. -/
lemma early_third (hh : 3 ≤ c.h) (i : ℕ) :
    3*c.earlyLoss i ≤ (1-c.tall i) + 2*(if i = c.L then (1:ℝ) else 0) := by
  rcases lt_trichotomy i c.L with he|rfl|he
  · rw [earlyLoss,tall,ite_eq_left he.le,ite_eq_left he.le,loss,ite_eq_left he,ite_eq_right he.ne]
    have hh' : (3:ℝ) ≤ c.h := by exact_mod_cast hh
    linarith only [(c.ramp (show i+1 ≤ c.L from he)).trans
      (one_div_le_one_div_of_le (by norm_num) hh')]
  · norm_num [earlyLoss,tall,loss]
  simp [earlyLoss,tall,he.not_ge,he.ne']

lemma short_cost {B : ℝ} (hh : 3 ≤ c.h) (he : c.smallLoss n P < B) :
    (3*c.D-2)*n - 3*B ≤ c.low P := by
  let f := fun i => if i = c.L then (1:ℝ) else 0
  let A := range (n*c.N) ∩ P
  have hm := c.blocks f n
  have hu : (∑ i ∈ A, f (c.index i)) ≤ n := by
    have h₁ := sum_le_sum_of_subset_of_nonneg
      (show A ⊆ range (n*c.N) from inter_subset_left)
      (f:=fun i => f (c.index i)) (fun _ _ _ => by unfold f; split <;> norm_num)
    rw [hm] at h₁
    simpa [f,N] using h₁
  have hx := c.split_sum n P c.earlyLoss
  rw [c.sum_earlyLoss] at hx
  change c.smallLoss n P + (∑ i ∈ A, c.earlyLoss (c.index i)) = _ at hx
  have ht := sum_le_sum (s:=A) fun i _ => c.early_third hh (c.index i)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at ht
  change 3*(∑ i ∈ A, c.earlyLoss (c.index i)) ≤ c.low A + 2*(∑ i ∈ A, f (c.index i)) at ht
  linarith only [ht,hu,hx,he,c.low_mono (show A ⊆ P from inter_subset_right)]

lemma short_loss (hh : 3 ≤ c.h) (he : c.smallLoss n P < c.b) :
    (3*c.D-2)*n - 3*c.b ≤ c.low P := c.short_cost hh he

lemma scarce (hl : c.b^2 ≤ c.l^c.L) (hh : 3 ≤ c.h)
    (hc : ∀ k ≤ c.b^2, Endpoints c.x (k*c.N) P)
    (hn : c.targetSize-1-3 ≤ n*c.D) (he : c.smallLoss n P < c.b) :
    rate c.l c.h*c.targetSize ≤ P.card+39 := by
  obtain ⟨k,hk,ht,hg,_⟩ := c.frontier hl hh c.bpos.le c.budget_pos P
  have hp := c.high_forced (c.necessary (hc _ hk) ht)
  have hq := c.short_loss hh he
  let i := min (n:ℝ) ((k:ℝ)+c.b)
  have h₁ : c.targetSize-4 ≤ c.D*i := by
    rw [show i = min (n:ℝ) ((k:ℝ)+c.b) from rfl,
      mul_min_of_nonneg _ _ (zero_le_one.trans c.D_lo)]
    exact le_min (by linarith only [hn])
      (by linarith only [hg,le_mul_of_one_le_left c.bpos.le c.D_lo])
  have h₂ := mul_le_mul_of_nonneg_left (show i ≤ (n:ℝ) from min_le_left ..)
    (by linarith only [c.D_lo] : 0 ≤ 3*c.D-2)
  have h₃ : i ≤ (k:ℝ)+c.b := min_le_right ..
  have hu : 3*c.targetSize - 16*c.b/3 - 12 ≤ P.card := by
    linarith only [hp,hq,c.split_count P,h₁,h₂,h₃]
  have hr := mul_le_mul_of_nonneg_right c.rate_bound (show 0 ≤ c.targetSize by
    unfold targetSize; positivity)
  unfold targetSize at hr hu ⊢
  linarith only [hr,hu,sq_nonneg (13*(c.b:ℝ)-128)]

/-- When the exterior is small, each missing large position increases
the lower bound on the number of small ones by b. The two prices
combine without a loss proportional to b. -/
lemma crossing_price {h l : ℕ} {J B Y M d : ℝ}
    (hl : 2 ≤ l) (hh : 3 ≤ h) (hb : 5 ≤ B) (hd : 0 ≤ d)
    (h₁ : (3 + ratio l*(1/(h:ℝ)))*J - Y - 1 + (B-1)*d ≤ M)
    (h₂ : h*(Y-3) - ((h:ℝ)-2)*J - d ≤ M) :
    rate l h * Y ≤ M+10 := by
  have hp : (3:ℝ) ≤ h := by exact_mod_cast hh
  have hn : (0:ℝ) < h := by linarith only [hp]
  have hr := zero_lt_one.trans_le (ratio_one hl)
  have ht : 3*h + ratio l ≤ (h:ℝ)*((h:ℝ)-2)*(B-1) := by
    have he : (h:ℝ) ≤ h*((h:ℝ)-2) := le_mul_of_one_le_right hn.le (by linarith)
    linarith only [mul_le_mul_of_nonneg_right hb (hn.le.trans he),he,hp,ratio_two hl]
  have hu : (3*h+ratio l)*J - h*Y - h + h*(B-1)*d ≤ h*M := by
    have he := mul_le_mul_of_nonneg_left h₁ hn.le
    field_simp at he
    linarith only [he]
  apply le_of_mul_le_mul_right _ (rate_den hl h)
  linarith only [mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ (h:ℝ)-2),
    mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 3*h+ratio l),
    congrArg (· * Y) (rate_eq hl h),mul_le_mul_of_nonneg_right ht hd,hr,hn,
    mul_le_mul_of_nonneg_left (ratio_two hl) hn.le]

lemma ample (hl : c.b^2 ≤ c.l^c.L) (hh : 3 ≤ c.h) (hn : n < c.b^2)
    (he : c.leave n P < c.K) (ht : c.K-1 < c.take (n+1) P) :
    rate c.l c.h*c.targetSize ≤ P.card+10 := by
  have hp := c.tall_before n P
  apply crossing_price (J:=n) (d:=c.missing n P) c.lo hh c.blo (le_max_right ..)
  · linarith only [hp,c.loss_before hl hn.le,c.K_le,he,c.gap_total n P,c.split_count P]
  · linarith only [hp,c.gain_crossing hl hn ht,c.split_count P]

theorem tight_lower (hl : c.b^2 ≤ c.l^c.L) (hh : 3 ≤ c.h)
    (hc : ∀ n ≤ c.b^2, Endpoints c.x (n*c.N) P) :
    rate c.l c.h*((c.b:ℝ)^2/3) ≤ (P.card:ℝ)+39 := by
  obtain ⟨n,hn,hs,hg,ht⟩ := c.frontier hl hh zero_le_one
    (by linarith only [c.budget_pos,c.blo]) P
  rcases c.fine (hc n hn) hs with he|he
  · rcases hn.eq_or_lt with rfl|hn
    · have h := c.high_forced he
      push_cast at h
      linarith only [h,c.split_count P,c.low_nonneg P,
        mul_le_mul_of_nonneg_right c.rate_bound (sq_nonneg (c.b:ℝ)),sq_nonneg ((c.b:ℝ)-1)]
    have h := c.ample hl hh hn he (ht.resolve_left hn.ne)
    unfold targetSize at h
    linarith only [h]
  exact c.scarce hl hh hc hg he

end Cycle

end Factor.Scalar

end
end TwoPrimeWindows.Returns
