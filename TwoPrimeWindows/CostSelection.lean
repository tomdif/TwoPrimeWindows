module
public import TwoPrimeWindows.CostPacking

/-!
# Repeating strict savings

First process all nondistinguished coordinates, then the distinguished
ones in the order in which their finite witnesses were chosen.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Cost

open Finset
open scoped Classical

noncomputable def through (Q : Set ℕ) (X : ℕ) :=
  (range (X+1)).filter fun q => q ∈ Q

noncomputable def late (Q : Set ℕ) (Y X : ℕ) := through Q X \ through Q Y

noncomputable def count (Q : Set ℕ) (X : ℕ) := (through Q X).card

variable {Q : Set ℕ} {s c p q k X Y L M : ℕ} {a : ℤ}
  {P T : Finset ℕ} {A B : Finset ℤ}

@[simp] lemma mem_through : q ∈ through Q X ↔ q ∈ Q ∧ q ≤ X := by
  simp [through,and_comm]

@[simp] lemma mem_late : q ∈ late Q Y X ↔ q ∈ Q ∧ Y < q ∧ q ≤ X := by
  simp only [late,mem_sdiff,mem_through]
  grind

def Multiples (M : ℕ) (A : Finset ℤ) : Prop :=
  ∀ x ∈ A, (M:ℤ) ∣ x

/-- At all cutoffs beyond L, the coordinates of P can be processed at cost s-1. -/
def Savings (s : ℕ) (Q : Set ℕ) (a : ℤ) (M Y L : ℕ) (P : Finset ℕ) : Prop :=
  P ⊆ late Q Y L ∧
  ∀ X ≥ L, ∀ A : Finset ℤ, Multiples M A →
    (∀ q ∈ late Q Y X \ P, Close s (s*a.natAbs) q A) →
      ∃ B ⊆ A, A.card ≤ (s-1)^P.card * B.card ∧
        ∀ q ∈ late Q Y X, Close s (s*a.natAbs) q B

theorem savings_empty (s : ℕ) (Q : Set ℕ) (a : ℤ) (M Y L : ℕ) :
    Savings s Q a M Y L ∅ := by
  refine ⟨empty_subset _,fun X _ A _ h => ⟨A,Subset.rfl,by simp,?_⟩⟩
  simpa using h

lemma late_mono {L' : ℕ} (h : L ≤ L') : late Q Y L ⊆ late Q Y L' := by
  intro q hq
  obtain ⟨hq,hy,hl⟩ := mem_late.mp hq
  exact mem_late.mpr ⟨hq,hy,hl.trans h⟩

/-- No selected coordinate may be needed as a witness for a previous one. -/
theorem Savings.step (h : Savings s Q a M Y L P) (hs : 2 ≤ s)
    (ha : Base s Q a M Y) (hp : p ∈ Q) (hy : Y < p) (hl : L < p)
    {U : ℕ} (hu : p ≤ U)
    (hw : ∀ b : ℤ, (M:ℤ) ∣ b →
      (∀ q ∈ Q, Y < q → q ≤ U → q ≠ p → Small s (s*a.natAbs) q b) →
      Small s 0 p b → (p:ℤ) ∣ b) :
    Savings s Q a M Y U (insert p P) := by
  have hn : p ∉ P := fun e => hl.not_ge (mem_late.mp (h.1 e)).2.2
  refine ⟨insert_subset (mem_late.mpr ⟨hp,hy,hu⟩)
    (h.1.trans (late_mono (by omega))),?_⟩
  intro X hx A hm hc
  have hold : ∀ q ∈ late Q Y L \ P, Close s (s*a.natAbs) q A := by
    intro q hq
    obtain ⟨he,hnq⟩ := mem_sdiff.mp hq
    have hl' := (mem_late.mp he).2.2
    exact hc q (mem_sdiff.mpr ⟨late_mono (by omega) he,by simp [hnq,show q ≠ p by omega]⟩)
  obtain ⟨B,hB,hb,hbc⟩ := h.2 L le_rfl A hm hold
  have hall (q : ℕ) (hq : q ∈ late Q Y X) (hne : q ≠ p) :
      Close s (s*a.natAbs) q B := by
    by_cases e : q ∈ P
    · exact hbc q (h.1 e)
    exact (hc q (mem_sdiff.mpr ⟨hq,by simp [e,hne]⟩)).subset hB
  have sep : Separated s p B := by
    intro x he y he'
    apply hw (x-y) (dvd_sub (hm x (hB he)) (hm y (hB he')))
    intro q hq hq' hq'' hne
    exact hall q (mem_late.mpr ⟨hq,hq',hq''.trans hx⟩) hne x he y he'
  obtain ⟨C,hC,hc',hc''⟩ := strict_selection hs (ha.positive p hp)
    (ha.reserve.trans hy.le) sep
  refine ⟨C,hC.trans hB,?_,?_⟩
  · rw [card_insert_of_notMem hn,pow_succ,Nat.mul_assoc]
    exact hb.trans (Nat.mul_le_mul_left _ hc')
  · intro q hq
    by_cases e : q = p
    · exact e.symm ▸ hc''
    exact (hall q hq e).subset hC

theorem Base.savings (ha : Base s Q a M Y) (hs : 2 ≤ s) (hr : Rigid s Q)
    (k : ℕ) : ∃ L, ∃ P : Finset ℕ, P.card = k ∧ Savings s Q a M Y L P := by
  induction k with
  | zero => exact ⟨Y,∅,rfl,savings_empty ..⟩
  | succ k ih =>
    obtain ⟨L,P,hP,h⟩ := ih
    obtain ⟨p,hp,hl⟩ := ha.unbounded ha.positive (max Y L)
    obtain ⟨hy,hl⟩ := max_lt_iff.mp hl
    obtain ⟨W,hw⟩ := ha.witness hr hp hy
    have hn : p ∉ P := fun e => hl.not_ge (mem_late.mp (h.1 e)).2.2
    refine ⟨max p W, insert p P, by rw [card_insert_of_notMem hn,hP],
      h.step hs ha hp hy hl (le_max_left _ _) ?_⟩
    exact fun b hd hh => hw b hd
      (fun q hq hq' hq'' => hh q hq hq' (hq''.trans (le_max_right _ _)))

/-- A list of equally spaced integer shifts. -/
def shifts (s M X : ℕ) : Finset ℤ :=
  (range (X/(2*s*M)+1)).image fun i : ℕ => (M:ℤ)*i

lemma shifts_size (hM : 0 < M) : (shifts s M X).card = X/(2*s*M)+1 := by
  unfold shifts
  rw [card_image_of_injOn,card_range]
  intro x _ y _ he
  have hm : (M:ℤ) ≠ 0 := by omega
  exact_mod_cast mul_left_cancel₀ hm he

lemma shifts_multiples : Multiples M (shifts s M X) := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  exact dvd_mul_right _ _

lemma shifts_bound (hs : 2 ≤ s) (hM : 0 < M)
    {z : ℤ} (hz : z ∈ shifts s M X) : 0 ≤ z ∧ 2*s*z.natAbs ≤ X := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  refine ⟨by positivity,?_⟩
  simp only [Int.natAbs_mul,Int.natAbs_natCast,← Nat.mul_assoc]
  rw [Nat.mul_comm _ i]
  exact (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hM)).mp
    (Nat.le_of_lt_succ (mem_range.mp hi))

/-- After every coordinate has been processed, two distinct shifts would
give a new integer survivor in the isolated residue class. -/
theorem Base.at_most_one (ha : Base s Q a M Y) (hs : 2 ≤ s)
    (hx : 2*Y ≤ X) (hA : A ⊆ shifts s M X)
    (hc : ∀ q ∈ late Q Y X, Close s (s*a.natAbs) q A) :
    A.card ≤ 1 := by
  apply card_le_one.mpr
  intro x he y he'
  have hd := dvd_sub (shifts_multiples x (hA he)) (shifts_multiples y (hA he'))
  have ht : Pass s Q (a+(x-y)) := by
    intro q hq
    rcases le_or_gt q Y with hy|hy
    · exact ha.early hd hq hy
    apply Small.translate
    rcases le_or_gt q X with hl|hl
    · exact hc q (mem_late.mpr ⟨hq,hy,hl⟩) x he y he'
    obtain ⟨h₁,h₂⟩ := shifts_bound hs ha.pos (hA he)
    obtain ⟨h₃,h₄⟩ := shifts_bound hs ha.pos (hA he')
    have he'' : 2*s*(x-y).natAbs ≤ X := by
      have h : (x-y).natAbs ≤ max x.natAbs y.natAbs := by omega
      rcases le_max_iff.mp h with h|h
      · exact (Nat.mul_le_mul_left _ h).trans h₂
      · exact (Nat.mul_le_mul_left _ h).trans h₄
    rw [Nat.mul_assoc] at he''
    have h₅ := ha.reserve
    exact ⟨x-y,by simp,by omega⟩
  have heq := ha.unique _ ht (by simpa using hd)
  omega

end LocalTransfer.Dyadic.Profile.Cost
