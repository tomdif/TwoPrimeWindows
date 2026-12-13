module
public import TwoPrimeWindows.CostPowers

/-!
# How many extra tests are needed to acquire powers of the base?

For any two sufficiently late cuts A and p, with A times s^v dividing
p, we need v+1 at most s to the number of tests off the descending
chain p, p/s, ... in the gap between A and p.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Cost

open Finset
open scoped Classical
variable {s A p q D v M c : ℕ} {a : ℤ} {Q : Set ℕ}

noncomputable def extras (s : ℕ) (Q : Set ℕ) (A p : ℕ) :=
  (late Q A p).filter fun q => ¬ ∃ i : ℕ, p = q*s^i

lemma Isolated.neg (ha : Isolated s Q a M) : Isolated s Q (-a) M := by
  refine ⟨ha.pos,fun q hq => (ha.pass q hq).neg,fun b hb hd => ?_⟩
  have hv : (M:ℤ) ∣ -b-a := by
    convert dvd_neg.mpr hd using 1
    ring
  have he := ha.unique (-b) (fun q hq => (hb q hq).neg) hv
  omega

lemma positive_isolation (pos : ∀ q ∈ Q, 0 < q) (hr : Rigid s Q) :
    ∃ a M, 0 ≤ a ∧ Isolated s Q a M := by
  obtain ⟨a,M,ha⟩ := isolation pos hr
  rcases le_or_gt 0 a with h|h
  · exact ⟨a,M,h,ha⟩
  · exact ⟨-a,M,by omega,ha.neg⟩

/-- A new divisor of D s^v has a large common factor with D, provided
D already contains a sufficiently large power of s. -/
lemma common_factor (hs : 2 ≤ s) (hd : 0 < D) (hw : s^c ∣ D)
    (hq : 0 < q) (he : q ∣ D*s^v) (hn : ¬q ∣ D) :
    ∃ g, c ≤ g ∧ g ∣ q ∧ g ∣ D := by
  rw [← Nat.factorization_prime_le_iff_dvd hq.ne' hd.ne'] at hn
  push Not at hn
  obtain ⟨r,hr,hh⟩ := hn
  have hp : 0 < s := by omega
  have e := (Nat.factorization_le_iff_dvd hq.ne'
    (show D*s^v ≠ 0 by positivity)).mpr he r
  rw [Nat.factorization_mul hd.ne' (by positivity),Finsupp.add_apply] at e
  have hr' : r ∣ s := by
    apply hr.dvd_of_dvd_pow (n:=v)
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h] at e
    omega
  have hD : r^c ∣ D := dvd_trans (pow_dvd_pow_of_dvd hr' c) hw
  have hc := (hr.pow_dvd_iff_le_factorization hd.ne').mp hD
  refine ⟨r^c,?_,(hr.pow_dvd_iff_le_factorization hq.ne').mpr (hc.trans hh.le),hD⟩
  exact c.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hr.two_le _)

lemma cover_extras (hs : 2 ≤ s) (pos : ∀ q ∈ Q, 0 < q)
    (hd : 0 < D) (hw : s^c ∣ D) (hA : Cut Q A) (ha : A ∣ D)
    (hp : Cut Q (D*s^v)) :
    Cover s D v c Q (extras s Q A (D*s^v)) := by
  intro q hq hl
  have hs' : 0 < s := by omega
  by_cases h : q ∣ D
  · exact .inl h
  right
  have hh : A < q := lt_of_not_ge (fun e => h (dvd_trans (hA.2 q hq e) ha))
  by_cases e : ∃ i : ℕ, D*s^v = q*s^i
  · obtain ⟨i,hi⟩ := e
    rcases le_total i v with hle|hle
    · left
      refine ⟨v-i,Nat.mul_right_cancel (show 0 < s^i by positivity) ?_⟩
      rw [← hi,Nat.mul_assoc,Nat.pow_sub_mul_pow _ hle]
    · exfalso
      apply h
      refine ⟨s^(i-v),Nat.mul_right_cancel (show 0 < s^v by positivity) ?_⟩
      rw [hi,Nat.mul_assoc,Nat.pow_sub_mul_pow _ hle]
  exact .inr ⟨mem_filter.mpr ⟨mem_late.mpr ⟨hq,hh,hl⟩,e⟩,
    common_factor hs hd hw (pos q hq) (hp.2 q hq hl) h⟩

/-- No summability assumption. A and p need not be consecutive cuts. -/
theorem valuation_bound (hs : 3 ≤ s) (pos : ∀ q ∈ Q, 0 < q)
    (hr : Rigid s Q) :
    ∃ Z, ∀ A ≥ Z, Cut Q A → ∀ p ≥ A, Cut Q p →
      ∀ v : ℕ, A*s^v ∣ p → v+1 ≤ s^(extras s Q A p).card := by
  obtain ⟨a,M,ha,h⟩ := positive_isolation pos hr
  let c := s*a.natAbs
  have hb := h.base pos (le_rfl : s*a.natAbs ≤ c)
  have hs' : 0 < s := by omega
  have hw : 0 < M*c.factorial*s^c := Nat.mul_pos hb.pos (Nat.pow_pos hs')
  obtain ⟨L,hL⟩ := determine_modulus pos hr hw
  refine ⟨max L c,fun A hA he p _ hp v hv => ?_⟩
  have hw' : M*c.factorial*s^c ∣ A := by
    exact_mod_cast hL A (fun q hq hq' => by
      exact_mod_cast he.2 q hq (by omega))
  obtain ⟨u,hu⟩ := hv
  let D := A*u
  have hd : p = D*s^v := by unfold D; rw [hu]; ring
  rw [hd] at hp ⊢
  have hpos : 0 < D := Nat.pos_of_ne_zero (by
    have := pos _ hp.1
    intro hn
    simp [hn] at this)
  have had : A ∣ D := dvd_mul_right _ _
  have hsub := dvd_trans hw' had
  have hd' : c ≤ D := by
    have := Nat.le_of_dvd hpos had
    omega
  have hc : s^c ∣ D := dvd_trans (dvd_mul_left _ _) hsub
  exact hb.power_obstruction (by omega) ha hpos hd'
    (dvd_trans (dvd_mul_right _ _) hsub) hp
    (fun q hq => pos q (mem_late.mp (mem_filter.mp hq).1).1)
    (cover_extras (by omega) pos hpos hc he had hp)

end LocalTransfer.Dyadic.Profile.Cost
