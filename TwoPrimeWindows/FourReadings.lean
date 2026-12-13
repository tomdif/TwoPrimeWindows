module
public import TwoPrimeWindows.OnePerInterval
public import TwoPrimeWindows.SevenStable

/-!
# Four readings suffice to meet all three open thirds simultaneously
For N=6m, take the four divisors 12m, 6m, 4m, 3m of 2N. This file
uses the actual residues and allows a prescribed divisor M on every reading.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile

variable {x : Profile} {m n : ℕ} {a : ℤ}

def visits (x : Profile) (q i : ℕ) : Prop :=
  ∃ a : ℤ, x.represents q a ∧
    (i:ℤ)*q < 3*a ∧ 3*a < ((i:ℤ)+1)*q

def packet (x : Profile) (m : ℕ) : Prop :=
  ∀ i : ℕ, i < 3 → ∃ q : ℕ,
    (q = 12*m ∨ q = 6*m ∨ q = 4*m ∨ q = 3*m) ∧ x.visits q i

lemma standard (x : Profile) (hn : 0 < n) :
    ∃ r : ℤ, x.represents n r ∧ 0 ≤ r ∧ r < (n:ℤ) := by
  have hp : (0:ℤ) < n := by exact_mod_cast hn
  refine ⟨x.value n % n, ?_, Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩
  unfold represents
  rw [Int.emod_def]
  exact ⟨-(x.value n / (n:ℤ)),by ring⟩

lemma notoutside_iff (hn : 0<n) : ¬x.outside n ↔ x.visits n 1 := by
  constructor
  · intro h
    obtain ⟨a,ha,lo,hi⟩ := x.standard hn
    have hu : ¬3*a.natAbs ≤ n := fun k => h ⟨_,ha,k⟩
    have hv : ¬3*(a-1*n).natAbs ≤ n := fun k => h ⟨_,ha.shift 1,k⟩
    exact ⟨_,ha,by omega,by omega⟩
  · rintro ⟨r,hr,h1,h2⟩ ⟨s,hs,hh⟩
    have dt := hr.diff hs
    have h0 : r-s ≠ 0 := by omega
    have bad := Int.natAbs_le_of_dvd_ne_zero dt h0
    rw [Int.natAbs_natCast] at bad
    omega

lemma packet_of_center (hm : 0<m) (hc : ¬x.outside (6*m)) : x.packet m := by
  obtain ⟨r,hr,lo,hi⟩ := x.standard (n:=12*m) (by positivity)
  have hr6 := hr.down (m:=6*m) (by positivity) (by positivity)
    (Nat.mul_dvd_mul_right (by decide : 6 ∣ 12) _)
  have hr4 := hr.down (m:=4*m) (by positivity) (by positivity)
    (Nat.mul_dvd_mul_right (by decide : 4 ∣ 12) _)
  have hr3 := hr.down (m:=3*m) (by positivity) (by positivity)
    (Nat.mul_dvd_mul_right (by decide : 3 ∣ 12) _)
  have hu (k : ℤ) : ¬3*(r-k*(↑(6*m:ℕ):ℤ)).natAbs ≤ 6*m :=
    fun h => hc ⟨_,hr6.shift k,h⟩
  have h0 := hu 0
  have h1 := hu 1
  have h2 := hu 2
  push_cast at h0 h1 h2 hi
  have sep : (2*(m:ℤ)<r ∧ r<4*(m:ℤ)) ∨ (8*(m:ℤ)<r ∧ r<10*(m:ℤ)) := by omega
  have mid := (notoutside_iff (by positivity)).mp hc
  intro i hi'
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl|rfl|rfl
  · rcases sep with h|h
    · exact ⟨_,Or.inl rfl,_,hr,by push_cast; omega,by push_cast; omega⟩
    · by_cases hh : 3*r < 28*(m:ℤ)
      · exact ⟨_,Or.inr (Or.inr (Or.inl rfl)),_,hr4.shift 2,
          by push_cast; omega,by push_cast; omega⟩
      · exact ⟨_,Or.inr (Or.inr (Or.inr rfl)),_,hr3.shift 3,
          by push_cast; omega,by push_cast; omega⟩
  · exact ⟨_,Or.inr (Or.inl rfl),mid⟩
  · rcases sep with h|h
    · by_cases hh : 8*(m:ℤ) < 3*r
      · exact ⟨_,Or.inr (Or.inr (Or.inl rfl)),_,hr4,
          by push_cast; omega,by push_cast; omega⟩
      · exact ⟨_,Or.inr (Or.inr (Or.inr rfl)),_,hr3,
          by push_cast; omega,by push_cast; omega⟩
    · exact ⟨_,Or.inl rfl,_,hr,by push_cast; omega,by push_cast; omega⟩

namespace Schedule

theorem sample_cofinal : cofinal sample := by
  intro m hm
  obtain ⟨i,hi⟩ := cofinal_base m hm
  refine ⟨start i,fun r hr => ?_⟩
  have hk : i ≤ index r := by
    by_contra! h
    have h' := increasing (show index r+1 ≤ i by omega)
    exact (not_le_of_gt (bracket r).2) (h'.trans hr)
  exact dvd_mul_of_dvd_right (hi _ hk) _

theorem recurring_packets (hx : ¬∃ z, x.ordinary z) (M : ℕ) (hM : 0<M) (R : ℕ) :
    ∃ r ≥ R, ∃ m : ℕ, 0<m ∧ M ∣ m ∧ sample r = 6*m ∧ x.packet m := by
  obtain ⟨J,hJ⟩ := sample_cofinal (6*M) (by positivity)
  obtain ⟨r,hr,h⟩ := infinite_returns hx (max R J)
  obtain ⟨a,ha⟩ := hJ r (by omega)
  have hp : 0 < sample r := lt_of_lt_of_le (by positivity) (locator r).1
  rw [mul_assoc] at ha
  have hn : ¬x.outside (sample r) := by
    rintro ⟨b,hb,hs⟩
    exact (h b hb).not_ge hs
  rw [ha] at hp hn
  exact ⟨r,by omega,M*a,by omega,dvd_mul_right M a,ha,
    packet_of_center (by omega) hn⟩

#print axioms recurring_packets
end Schedule
end LocalTransfer.Dyadic.Profile
