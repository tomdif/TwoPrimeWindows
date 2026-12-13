module
public import TwoPrimeWindows.CircleCompletion

/-!
# Sharpness on a single circle

An alternating orbit gives an obstruction at both endpoints of the
open target. The adversary chooses the target and the exterior word
after the proposed set of correction positions is known.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Circle

variable {b n q k : ℕ} {P U V : Finset ℕ} {u y : ℝ}

/-- A lifted orbit with phases alternating between 1/q and -1/q. -/
def periodic (q : ℕ) (j : ℕ) (_ : Fin 1) : ℝ :=
  (↑(q-1:ℕ):ℝ)^j * (1/q)

def periodicOrbit (hq : 3 ≤ q) (hb : q ≤ b+1) : Orbit (periodic q) b where
  scale := fun _ => q-1
  lo := fun _ => by omega
  hi := fun _ => by omega
  step := fun _ _ => by simp only [periodic,pow_succ']; ring

def alt (u : ℝ) (j : ℕ) := if j%2=0 then u else -u

lemma periodic_lift (hq : 1 ≤ q) (j : ℕ) :
    ∃ m : ℤ, periodic q j 0 = alt (1/q) j + m := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  induction j with
  | zero => exact ⟨0,by simp [periodic,alt]⟩
  | succ j ih =>
    obtain ⟨m,hm⟩ := ih
    rw [show periodic q j.succ 0 = (↑(q-1:ℕ):ℝ) * periodic q j 0 by
      simp only [periodic,pow_succ',mul_assoc],hm,Nat.cast_sub hq,Nat.cast_one]
    by_cases h : j%2=0
    · refine ⟨1+((q:ℤ)-1)*m,?_⟩
      simp only [alt,ite_eq_left h,ite_eq_right (show ¬ j.succ%2=0 by omega)]
      push_cast
      field_simp
      ring
    refine ⟨-1+((q:ℤ)-1)*m,?_⟩
    simp only [alt,ite_eq_right h,ite_eq_left (show j.succ%2=0 by omega)]
    push_cast
    field_simp
    ring

lemma periodic_sum (hq : 1 ≤ q) (V : Finset ℕ) :
    ∃ m : ℤ, pointSum (periodic q) V 0 = (∑ j ∈ V, alt (1/q) j) + m := by
  choose m hm using periodic_lift hq
  refine ⟨∑ j ∈ V, m j,?_⟩
  simp only [pointSum,hm,sum_add_distrib,Int.cast_sum]

def positive (P : Finset ℕ) := P.filter fun j => j%2=0
def negative (P : Finset ℕ) := P.filter fun j => j%2≠0

lemma signs (u : ℝ) (U : Finset ℕ) :
    (∑ j ∈ positive U, alt u j) - (∑ j ∈ negative U, alt u j) = U.card*u := by
  rw [positive,negative,sum_filter,sum_filter,← sum_sub_distrib]
  have he (j : ℕ) : (if j%2=0 then alt u j else 0) -
      (if j%2≠0 then alt u j else 0) = u := by
    by_cases h : j%2=0 <;> simp [alt,h]
  simp only [he,sum_const,nsmul_eq_mul]

lemma sign_error (hu : 0 ≤ u) {B : Finset ℕ} (hb : B ⊆ P) :
    0 ≤ (∑ j ∈ positive P, alt u j) - (∑ j ∈ B, alt u j) ∧
    (∑ j ∈ positive P, alt u j) - (∑ j ∈ B, alt u j) ≤ P.card*u := by
  have he : B = P.filter (fun j => j ∈ B) := by
    ext j
    exact ⟨fun hj => mem_filter.mpr ⟨hb hj,hj⟩,fun hj => (mem_filter.mp hj).2⟩
  let z := fun j => (if j%2=0 then alt u j else 0) - (if j ∈ B then alt u j else 0)
  have hz (j : ℕ) : 0 ≤ z j ∧ z j ≤ u := by
    by_cases h : j%2=0 <;> by_cases h' : j ∈ B <;> simp [z,h,h',alt,hu]
  have ha : (∑ j ∈ positive P, alt u j) - (∑ j ∈ B, alt u j) = ∑ j ∈ P, z j := by
    rw [positive,sum_filter,he,sum_filter,← sum_sub_distrib]
  rw [ha]
  refine ⟨sum_nonneg fun j _ => (hz j).1,?_⟩
  exact (sum_le_sum (fun j _ => (hz j).2)).trans (by rw [sum_const,nsmul_eq_mul])

lemma reject (hl : 1/3 ≤ -y) (hh : -y ≤ 2/3) : 1/3 ≤ circleDist y := by
  by_contra! hn
  obtain ⟨a,ha⟩ := close_iff.mpr (le_refl (circleDist y))
  rcases le_or_gt 0 a with h|h
  · have ht : (0:ℝ) ≤ a := by exact_mod_cast h
    linarith only [hl,ht,hn,(abs_le.mp ha).1]
  have ht : (a:ℝ) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
  linarith only [hh,ht,hn,(abs_le.mp ha).2]

/-- Fix k further positions and make each contribute positively to
the target minus the proposed completion. Even the best choice leaves
an error in the closed middle third. -/
theorem obstruction (hk : 0 < k) (hp : P ⊆ V) (hs : P.card ≤ k)
    (hv : P.card+k ≤ V.card) :
    ¬ Completes (periodic (3*k)) 3 V P := by
  obtain ⟨U,hu,he⟩ := exists_subset_card_eq
    (show k ≤ (V \ P).card by rw [card_sdiff_of_subset hp]; omega)
  have hd : Disjoint (positive P) (positive U) := by
    rw [disjoint_left]
    exact fun _ hj hj' => (mem_sdiff.mp (hu (mem_filter.mp hj').1)).2 (mem_filter.mp hj).1
  let A := negative U
  let C := positive P ∪ positive U
  have ha : A ⊆ V \ P := (filter_subset ..).trans hu
  have hc : C ⊆ V := union_subset ((filter_subset ..).trans hp)
    ((filter_subset ..).trans (hu.trans sdiff_subset))
  intro h
  obtain ⟨B,hb,hgood⟩ := h C hc A ha
  have hq : 1 ≤ 3*k := by omega
  let u := 1/(↑(3*k:ℕ):ℝ)
  have ht : (k:ℝ)*u = 1/3 := by
    unfold u
    push_cast
    field_simp
  let S := fun T : Finset ℕ => ∑ j ∈ T, alt u j
  have h₁ : S (positive U) - S A = 1/3 := by
    exact (signs u U).trans (by rw [he,ht])
  have hu' : 0 ≤ u := by unfold u; positivity
  obtain ⟨h₂,h₃⟩ := sign_error hu' hb
  have h₄ : S (positive P) - S B ≤ 1/3 :=
    h₃.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hu').trans_eq ht)
  change 0 ≤ S (positive P) - S B at h₂
  have h₅ : S C = S (positive P) + S (positive U) := sum_union hd
  have hr : 1/3 ≤ circleDist (S A + S B - S C) := by
    apply reject <;> linarith only [h₁,h₂,h₄,h₅]
  obtain ⟨a,ha'⟩ := periodic_sum hq A
  obtain ⟨c,hc'⟩ := periodic_sum hq C
  obtain ⟨z,hz'⟩ := periodic_sum hq B
  have hh := hgood 0
  rw [ha',hz',hc'] at hh
  change circleDist (S A + a + (S B + z) - (S C + c)) < 1/(↑(3:ℕ):ℝ) at hh
  rw [show S A + a + (S B + z) - (S C + c) = S A + S B - S C + ↑(a+z-c) by
    push_cast; ring,dist_move] at hh
  norm_num at hh
  exact hr.not_gt hh

theorem lower (hb : 2 ≤ b) (n : ℕ) :
    ∃ x : ℕ → Fin 1 → ℝ, Nonempty (Orbit x b) ∧
      ∀ P ⊆ range n, Completes x 3 (range n) P → worst b n ≤ P.card := by
  let k := min (n/2) ((b+1)/3)
  let l := max 1 k
  have hq : 3 ≤ 3*l := by unfold l; omega
  have hq' : 3*l ≤ b+1 := by unfold l k; omega
  refine ⟨periodic (3*l),⟨periodicOrbit hq hq'⟩,?_⟩
  intro P hp h
  by_contra! hn
  have ht : P.card ≤ k ∧ 0 < n := by unfold worst at hn; unfold k; split at hn <;> omega
  exact obstruction (k:=l) (by unfold l; omega) hp (ht.1.trans (le_max_right ..))
    (by rw [card_range]; unfold l k at *; omega) h

/-- The exact uniform answer, for every length including zero and
every bound on integer multipliers. -/
theorem sharp (hb : 2 ≤ b) (n m : ℕ) :
    (∀ {x : ℕ → Fin 1 → ℝ}, Orbit x b → ∃ P ⊆ range n,
      P.card ≤ m ∧ Completes x 3 (range n) P) ↔ worst b n ≤ m := by
  constructor
  · intro h
    obtain ⟨x,⟨o⟩,hx⟩ := lower hb n
    obtain ⟨P,hp,ht,hc⟩ := h o
    exact (hx P hp hc).trans ht
  intro hm x o
  obtain ⟨P,hp,ht,hc⟩ := upper o n
  exact ⟨P,hp,ht.trans hm,hc⟩

end Circle

end
end TwoPrimeWindows.Returns
