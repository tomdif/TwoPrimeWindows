module
public import TwoPrimeWindows.MiddleIrrational

/-!
# Every bit sequence has a nonrational realization that escapes the strip

Read a bit using the centered representative one row past the grid point.
The assertions about the profiles are invariant under changing representatives.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile
namespace Signals
variable {x : Profile} {s : ℕ → Bool} {B C : ℕ} (hb : 3*C ≤ B) (hc : 0<C)
    (hx : ∀ j, x.represents (q s B C j) (a s B C j))

def bit (x : Profile) (B C j : ℕ) : Prop :=
  ∃ z : ℤ, x.represents (C * B^(grid j + 1)) z ∧ 3*z.natAbs < B^grid j

include hb hc hx

theorem read (j) : bit x B C j ↔ s j = true := by
  have hB : 0<B := by omega
  have h := small s hb hc j
  constructor
  · rintro ⟨z,hz,hs⟩
    by_contra he
    have eq : q s B C j = C*B^grid j := by simp [q,atRow,he]
    have hd : q s B C j ∣ C * B^(grid j + 1) := by
      rw [eq]
      exact mul_dvd_mul (dvd_refl _) (pow_dvd_pow B (by omega))
    have ht : B^grid j ≤ q s B C j := by rw [eq]; exact Nat.le_mul_of_pos_left _ hc
    have heq : a s B C j = z :=
      short_equal (hx j) hz (by rw [eq];positivity) (by positivity) hd (by omega)
    have hl := (hx (j+1)).down (show 0 < C*B^(grid j+1) by positivity)
      (by unfold q; positivity) (mul_dvd_mul (dvd_refl _) (pow_dvd_pow B (by
        have := jump_gap s j
        have := band s j
        have := (band s (j+1)).1
        omega)))
    rw [← heq] at hz
    have dv := Int.natAbs_dvd_natAbs.mpr (hl.diff hz)
    rw [Int.natAbs_natCast,(jumps s B C j).2,eq,pow_succ,← mul_assoc] at dv
    have hp : 0<C*B^grid j := by positivity
    have := Nat.le_of_dvd hp dv
    have := Nat.mul_lt_mul_of_pos_left (show 1 < B by omega) hp
    omega
  · intro he
    exact ⟨a s B C j,by simpa [q,atRow,he] using hx j,h.2⟩

lemma every_row (k : ℕ) (hk : 2 ≤ k) :
    ∃ z : ℤ, x.represents (C*B^k) z ∧ 3*z.natAbs < B^k := by
  classical
  have hB : 0<B := by omega
  have ex : ∃ j, k ≤ atRow s j :=
    ⟨k,le_trans (by have := grid_le k;omega) (band s k).1⟩
  let j := Nat.find ex
  have hj : k ≤ atRow s j := Nat.find_spec ex
  refine ⟨a s B C j,(hx j).down (by positivity) (by unfold q; positivity)
    (mul_dvd_mul (dvd_refl _) (pow_dvd_pow B hj)),?_⟩
  cases ej : j with
  | zero =>
    have qg : grid 0 = 2 := rfl
    exact (small s hb hc 0).2.trans_le (Nat.pow_le_pow_right hB (by omega))
  | succ i =>
    have hi : atRow s i < k := lt_of_not_ge (Nat.find_min ex (m:=i) (by change i < j;omega))
    have t := Nat.mul_lt_mul_of_pos_left (short_after s hb hc i) (by decide : 0<3)
    refine t.trans_le ?_
    rw [q,← mul_assoc]
    exact (Nat.mul_le_mul_right _ hb).trans
      (by rw [← pow_succ'];exact Nat.pow_le_pow_right hB hi)

end Signals

theorem hidden_bits {B L : ℕ} (hw : 3*2^L ≤ B) (s : ℕ → Bool) :
    ∃ x : Profile, x.strip B L ∧ ¬x.rational_on B ∧
      ∀ j, Signals.bit x B (2^L) j ↔ s j = true := by
  have hc : 0<2^L := by positivity
  have hb : 0<B := by omega
  obtain ⟨x,hx⟩ := Signals.exists_lift s hw hc
  refine ⟨x,⟨2,?_⟩,Signals.not_rational hw hc hx,Signals.read hw hc hx⟩
  intro k hk i hi
  obtain ⟨z,hz,hs⟩ := Signals.every_row hw hc hx k hk
  refine ⟨z,hz.down (by positivity) (by positivity)
    (mul_dvd_mul (pow_dvd_pow _ hi) (dvd_refl _)),?_⟩
  exact hs.le.trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem exact_strip_threshold {B L : ℕ} (hb : 2 ∣ B) (hp : 0 < B) :
    (∀ x : Profile, x.strip B L → ∃ z : ℤ, x.common B z) ↔ B < 3*2^L := by
  constructor
  · intro h
    by_contra! ht
    obtain ⟨x,hx,hs,_⟩ := hidden_bits ht (fun _ => false)
    obtain ⟨z,hz⟩ := h x hx
    exact hs hz.rational
  · exact fun h x hx => ((strip_iff hb hp h).mp hx).exists

#print axioms hidden_bits
#print axioms exact_strip_threshold
end LocalTransfer.Dyadic.Profile
