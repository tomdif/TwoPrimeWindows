module
public import TwoPrimeWindows.CostCuts

/-!
# An obstruction to rapid growth of the radix part of a modulus

At p = D s^v consider v+1 candidates D, D s, ..., D s^v. Every
forward difference, after translation by the isolated nonnegative
survivor, passes the tests at D s^t. Other tests must separate them.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Cost

open Finset
variable {s D v i j t q M Y : ℕ} {a b : ℤ} {Q : Set ℕ} {E : Finset ℕ}
  {A : Finset ℤ}

/-- When the period and the difference share a large factor, the single
point of slack in a half-open arc is enough for the translation. -/
lemma Small.reserve {g c : ℕ} (h : Small s 1 q b) (hq : g ∣ q)
    (hb : (g:ℤ) ∣ b) (hc : c ≤ g) : Small s c q b := by
  obtain ⟨z,hz,hle⟩ := h
  have hgz : (g:ℤ) ∣ z := by
    simpa using dvd_add (dvd_trans (show (g:ℤ) ∣ q by exact_mod_cast hq) hz) hb
  have hd : g ∣ z.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hgz
  have he : g ∣ q - s*z.natAbs := Nat.dvd_sub hq (dvd_mul_of_dvd_right hd _)
  have he' := Nat.le_of_dvd (show 0 < q - s*z.natAbs by omega) he
  exact ⟨z,hz,by omega⟩

/-- Each extra test costs at most a factor s for strict arc selection. -/
lemma half_open (hs : 2 ≤ s) (he : ∀ q ∈ E, 0 < q) (A : Finset ℤ) :
    ∃ B ⊆ A, A.card ≤ s^E.card*B.card ∧ ∀ q ∈ E, Close s 1 q B := by
  induction E using Finset.induction_on with
  | empty => exact ⟨A,Subset.rfl,by simp,by simp⟩
  | @insert q E hn ih =>
    have hq := he q (mem_insert_self ..)
    obtain ⟨B,hB,hb,hbc⟩ := ih (fun p hp => he p (mem_insert_of_mem hp))
    obtain ⟨C,hC,hc,hcc⟩ := arc_packing hs hq (show 1 ≤ q by omega) B
    rw [Nat.sub_add_cancel hq,Nat.mul_right_comm s] at hc
    have hle := Nat.le_of_mul_le_mul_right hc hq
    refine ⟨C,hC.trans hB,?_,?_⟩
    · rw [card_insert_of_notMem hn,pow_succ,Nat.mul_assoc]
      exact hb.trans (Nat.mul_le_mul_left _ hle)
    · intro p hp
      rcases mem_insert.mp hp with rfl|h
      · exact hcc
      · exact (hbc p h).subset hC

lemma mul_power_le (hs : 2 ≤ s) (D : ℕ) (h : i ≤ t) :
    D*s^i ≤ D*s^t := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)

lemma mul_power_step (hs : 2 ≤ s) (D : ℕ) (h : i < t) :
    s*(D*s^i) ≤ D*s^t := by
  calc
    _ = D*s^(i+1) := by rw [pow_succ]; ring
    _ ≤ _ := mul_power_le hs D h

/-- The sign of the difference is fixed by i < j. -/
theorem chain_difference (hs : 2 ≤ s) (hi : i < j)
    (ha : 0 ≤ a) (hD : s*a.natAbs ≤ D) (t : ℕ) :
    Small s 0 (D*s^t) (a+((D*s^j:ℕ) - (D*s^i:ℕ) : ℤ)) := by
  have hlo : D ≤ D*s^i := by simpa using mul_power_le hs D (Nat.zero_le i)
  have hle : a.natAbs ≤ D*s^i :=
    (Nat.le_mul_of_pos_left _ (show 0 < s by omega)).trans (hD.trans hlo)
  by_cases hj : j < t
  · have hle' := mul_power_le hs D hi.le
    have hh := mul_power_step hs D hj
    exact ⟨a+((D*s^j:ℕ) - (D*s^i:ℕ) : ℤ),by simp,by
      rw [Nat.add_zero]
      exact (Nat.mul_le_mul_left _ (by omega)).trans hh⟩
  have hdj : ((D*s^t:ℕ):ℤ) ∣ ((D*s^j:ℕ):ℤ) := by
    exact_mod_cast (mul_dvd_mul (dvd_refl D) (pow_dvd_pow s (by omega : t ≤ j)))
  by_cases he : i < t
  · have hh := mul_power_step hs D he
    refine ⟨a-(D*s^i:ℕ),?_,?_⟩
    · convert dvd_neg.mpr hdj using 1
      ring
    · rw [Nat.add_zero]
      exact (Nat.mul_le_mul_left _ (by omega)).trans hh
  · have hdi : ((D*s^t:ℕ):ℤ) ∣ ((D*s^i:ℕ):ℤ) := by
      exact_mod_cast (mul_dvd_mul (dvd_refl D) (pow_dvd_pow s (by omega : t ≤ i)))
    have hlt : D ≤ D*s^t := by simpa using mul_power_le hs D (Nat.zero_le t)
    exact (show Small s 0 (D*s^t) a from ⟨a,by simp,by omega⟩).add_dvd (dvd_sub hdj hdi)

/-- Through p, each test either fixes the shifts, belongs to the radix
chain, or is among a specified family E with adequate common factors. -/
def Cover (s D v c : ℕ) (Q : Set ℕ) (E : Finset ℕ) : Prop :=
  ∀ q ∈ Q, q ≤ D*s^v → q ∣ D ∨ (∃ t : ℕ, q = D*s^t) ∨
    (q ∈ E ∧ ∃ g : ℕ, c ≤ g ∧ g ∣ q ∧ g ∣ D)

def powers (s D v : ℕ) : Finset ℤ :=
  (range (v+1)).image fun i : ℕ => ((D*s^i:ℕ):ℤ)

lemma powers_increasing (hs : 2 ≤ s) (hd : 0 < D) (h : i < j) :
    D*s^i < D*s^j :=
  Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by omega) h) hd

lemma powers_size (hs : 2 ≤ s) (hd : 0 < D) : (powers s D v).card = v+1 := by
  unfold powers
  rw [card_image_of_injOn,card_range]
  intro i _ j _ he
  change ((D*s^i:ℕ):ℤ) = ((D*s^j:ℕ):ℤ) at he
  rcases lt_trichotomy i j with h|h|h
  · have := powers_increasing hs hd h
    omega
  · exact h
  · have := powers_increasing hs hd h
    omega

theorem Base.power_obstruction (hb : Base s Q a M Y) (hs : 2 ≤ s)
    (ha : 0 ≤ a) (hd : 0 < D) (hy : Y ≤ D) (hm : M ∣ D)
    (hp : Cut Q (D*s^v)) (he : ∀ q ∈ E, 0 < q)
    (hc : Cover s D v (s*a.natAbs) Q E) : v+1 ≤ s^E.card := by
  obtain ⟨B,hB,hcard,hclose⟩ := half_open hs he (powers s D v)
  have go (i j : ℕ) (hi : i < j) (hj : j ≤ v)
      (hi' : ((D*s^i:ℕ):ℤ) ∈ B) (hj' : ((D*s^j:ℕ):ℤ) ∈ B) : False := by
    let z : ℤ := (D*s^j:ℕ) - ((D*s^i:ℕ):ℤ)
    have hdz : (D:ℤ) ∣ z := dvd_sub
      (by exact_mod_cast (dvd_mul_right D (s^j))) (by exact_mod_cast (dvd_mul_right D (s^i)))
    have hpass (q : ℕ) (hq : q ∈ Q) (hl : q ≤ D*s^v) : Small s 0 q (a+z) := by
      rcases hc q hq hl with h|⟨t,rfl⟩|⟨hx,g,hg,hgq,hgd⟩
      · exact (hb.pass q hq).add_dvd (dvd_trans (by exact_mod_cast h) hdz)
      · exact chain_difference hs hi ha (hb.reserve.trans hy) t
      · exact ((hclose q hx _ hj' _ hi').reserve hgq
          (dvd_trans (by exact_mod_cast hgd) hdz) hg).translate
    have hmz := dvd_trans (show (M:ℤ) ∣ D by exact_mod_cast hm) hdz
    have hx := hb.at_cut hp (dvd_mul_of_dvd_left hm _) (by simpa using hmz) hpass
    have hx' : ((D*s^v:ℕ):ℤ) ∣ z := by simpa using hx
    have hgt := powers_increasing hs hd hi
    have hle := mul_power_le hs D hj
    have hpos : 0 < D*s^i := Nat.mul_pos hd (Nat.pow_pos (by omega))
    have hz : 0 < z := by unfold z; omega
    have hle' := Int.natAbs_le_of_dvd_ne_zero hx' hz.ne'
    unfold z at hle'
    omega
  have hsmall : B.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (hB hx)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (hB hy')
    rcases lt_trichotomy i j with h|h|h
    · exact (go i j h (Nat.le_of_lt_succ (mem_range.mp hj)) hx hy').elim
    · rw [h]
    · exact (go j i h (Nat.le_of_lt_succ (mem_range.mp hi)) hy' hx).elim
  rw [powers_size hs hd] at hcard
  simpa using hcard.trans (Nat.mul_le_mul_left _ hsmall)

end LocalTransfer.Dyadic.Profile.Cost
