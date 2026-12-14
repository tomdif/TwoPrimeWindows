module
public import TwoPrimeWindows.WindowPattern

/-!
# A shortest-period realization of the width pattern

Take the whole prime-power part of the denominator at each assigned
prime. Multiply the numerator and denominator at the next position
by that product. This preserves the fractions and realizes all the
required directed edges.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Windows

open Finset
open scoped Classical

variable {ι : Type*} {S T : Finset ι} {q d s r : ι → ℕ} {P p : ℕ} {i j k : ι} {f g : ι → ι}

/-- Positive proper width fractions in lowest terms. -/
structure Widths (S : Finset ι) (r s : ι → ℕ) : Prop where
  pos : ∀ i ∈ S, 0 < r i
  lt : ∀ i ∈ S, r i < s i
  reduced : ∀ i ∈ S, (s i).Coprime (r i)

lemma Widths.positive (hw : Widths S r s) (hi : i ∈ S) : 0 < s i :=
  (hw.pos _ hi).trans (hw.lt _ hi)

/-- Keep the full powers of the primes absent from the previous width. -/
noncomputable def part (s : ι → ℕ) (g : ι → ι) (i : ι) : ℕ :=
  ((s i).factorization.filter (fun p => ¬ p ∣ s (g i))).prod (· ^ ·)

private lemma filter_le (s : ι → ℕ) (g : ι → ι) (i : ι) :
    (s i).factorization.filter (fun p => ¬ p ∣ s (g i)) ≤ (s i).factorization := by
  intro p
  rw [Finsupp.filter_apply]
  split <;> simp

theorem part_dvd (s : ι → ℕ) (g : ι → ι) (i : ι) : part s g i ∣ s i :=
  Nat.prod_pow_dvd_of_le_factorization (filter_le s g i)

lemma part_value (s : ι → ℕ) (g : ι → ι) (i : ι) (p : ℕ) :
    (part s g i).factorization p = if ¬ p ∣ s (g i) then (s i).factorization p else 0 := by
  rw [part,Nat.factorization_prod_pow_eq_self_of_le_factorization (filter_le s g i),
    Finsupp.filter_apply]

lemma part_pos (hs : 0 < s i) (g : ι → ι) : 0 < part s g i :=
  Nat.pos_of_dvd_of_pos (part_dvd ..) hs

lemma part_iff (hs : 0 < s i) (hp : p.Prime) :
    p ∣ part s g i ↔ Assigned s g i p := by
  have he := Nat.factorization_eq_zero_iff (part s g i) p
  rw [part_value] at he
  simp only [hp,(part_pos hs g).ne',not_true_eq_false,or_false,false_or] at he
  by_cases hd : p ∣ s (g i)
  · simp only [hd,not_true_eq_false,↓reduceIte,true_iff] at he
    simp [he,Assigned,hd]
  · have hz := Nat.factorization_eq_zero_iff (s i) p
    simp only [hp,hs.ne',not_true_eq_false,or_false,false_or] at hz
    simp only [hd,not_false_eq_true,↓reduceIte,hz] at he
    simp only [Assigned,hp,hd,not_false_eq_true,and_true,true_and]
    exact not_iff_not.mp he.symm

/-- Equality of the given fractions and the actual window sizes. -/
def HasWidths (S : Finset ι) (q d r s : ι → ℕ) : Prop :=
  ∀ i ∈ S, d i * s i = q i * r i

lemma HasWidths.denom_eq (he : HasWidths S q d r s) (hw : Widths S r s)
    (h : Valid S q d P) (hi : i ∈ S) : denom q d i = s i := by
  have hs := hw.positive hi
  have hd := (hw.reduced i hi).dvd_of_dvd_mul_right
    (show s i ∣ q i * r i by rw [← he i hi]; exact dvd_mul_left ..)
  obtain ⟨m,hm⟩ := hd
  have hp := h.period hi
  rw [hm] at hp
  have hu : 0 < m := Nat.pos_of_ne_zero fun hz => by simp [hz] at hp
  have ht : d i = r i * m := by
    apply Nat.eq_of_mul_eq_mul_right hs
    rw [he i hi,hm]
    ring
  rw [denom,hm,ht,Nat.gcd_mul_right,(hw.reduced i hi).gcd_eq_one,
    one_mul,Nat.mul_div_cancel _ hu]

/-- Scale the input x at i by the assigned part from the preceding width. -/
noncomputable def link (s : ι → ℕ) (g : ι → ι) (x : ι → ℕ) (i : ι) : ℕ :=
  x i * part s g (g i)

theorem linked_widths (S : Finset ι) (r s : ι → ℕ) (g : ι → ι) :
    HasWidths S (link s g s) (link s g r) r s := by
  intro i _
  unfold link
  ring

theorem Tour.valid (ht : Tour S f g) (hw : Widths S r s) :
    Valid S (link s g s) (link s g r) (∏ i ∈ S, s i) := by
  have hp (i : ι) (hi : i ∈ S) := part_pos (hw.positive (ht.prev i hi)) g
  refine ⟨prod_pos (fun i hi => hw.positive hi),fun i hi => Nat.mul_pos (hw.pos i hi) (hp i hi),
    fun i hi => Nat.mul_lt_mul_of_pos_right (hw.lt i hi) (hp i hi),fun i hi => ?_⟩
  rw [← mul_prod_erase S _ hi]
  have hg : g i ∈ S.erase i := mem_erase.mpr ⟨(ht.ne_prev hi).symm,ht.prev i hi⟩
  exact Nat.mul_dvd_mul (dvd_refl _) ((part_dvd ..).trans (dvd_prod_of_mem s hg))

end LocalTransfer.Dyadic.Profile.Windows
