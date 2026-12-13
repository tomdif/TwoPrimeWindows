module
public import TwoPrimeWindows.MiddleStrip

/-!
# Finite missed strips and integer approximation

The final theorem gives an equivalence for every rational slope with
arbitrarily large additive slack. In particular the two limsup ratios agree.
The finite implications keep the losses in rows explicit.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Gaps

variable {x : Profile} {B L m n : ℕ}

/-- All rows from m to n, inclusive, avoid the open middle third. -/
def missed (x : Profile) (B L m n : ℕ) : Prop :=
  ∀ j, m ≤ j → j ≤ n → ∀ h ≤ L, x.outside (2^h*B^j)

/-- Agreement to level n with an integer of size at most B^m. -/
def close (x : Profile) (B m n : ℕ) : Prop :=
  ∃ a : ℤ, a.natAbs ≤ B^m ∧ x.represents (B^n) a

/-- P/Q is exceeded at arbitrarily late starts, with unbounded additive
    excess Q*n-P*m and unbounded interval length. -/
def excess (R : ℕ → ℕ → Prop) (P Q : ℕ) : Prop :=
  ∀ J D : ℕ, ∃ m n, J ≤ m ∧ m + D ≤ n ∧ P*m + D < Q*n ∧ R m n

theorem late_strict (x : Profile) (L : ℕ) (hb : 2 ∣ B) (hp : 0 < B) :
    ∃ K, ∀ j ≥ K, ∀ h ≤ L,
      x.outside (2^h*B^j) → x.inArc (2^h*B^j) := by
  suffices hh : ∃ K, ∀ j ≥ K, ∀ h ≤ L, ¬ x.edge (2^h*B^j) by
    obtain ⟨K,hK⟩ := hh
    refine ⟨K,fun j hj h hi u => ?_⟩
    obtain ⟨a,ha,hs⟩ := u
    exact ⟨a,ha,hs.lt_of_ne (fun e => hK j hj h hi ⟨a,ha,e⟩)⟩
  by_cases e : ∃ j, ∃ h ≤ L, x.edge (2^h*B^j)
  · obtain ⟨j,h,hi,hh⟩ := e
    obtain ⟨K,hK⟩ := strip_clear (L:=L) hb j h hi hh.div
    refine ⟨K,fun k hk r _ => ?_⟩
    exact hh.incompatible (by positivity) (by positivity)
      (dvd_trans (hK k hk) (dvd_mul_left _ _))
  · exact ⟨0,fun j _ h hi hh => e ⟨j,h,hi,hh⟩⟩

/-- One integer explains the whole late interval, with no loss at either end. -/
theorem interval_to_integer (x : Profile) (hb : 2 ∣ B) (hp : 0 < B)
    (hw : B < 3*2^L) :
    ∃ K, ∀ m n, K ≤ m → m ≤ n → missed x B L m n →
      ∃ a : ℤ, 3*a.natAbs < B^m ∧ x.represents (2^L*B^n) a := by
  obtain ⟨K,hK⟩ := late_strict x L hb hp
  refine ⟨K,?_⟩
  intro m n hs hmn hv
  have atRow (j : ℕ) (hj : m ≤ j) (ht : j ≤ n) :
      ∃ a : ℤ, x.represents (2^L*B^j) a ∧ 3*a.natAbs < B^j :=
    row_end fun h hi => hK j (hs.trans hj) h hi (hv j hj ht h hi)
  obtain ⟨a,ha,ha'⟩ := atRow m le_rfl hmn
  refine ⟨a,ha',?_⟩
  have same (j : ℕ) (hj : m ≤ j) (ht : j ≤ n) :
      x.represents (2^L*B^j) a ∧ 3*a.natAbs < B^j := by
    induction j,hj using Nat.le_induction with
    | base => exact ⟨ha,ha'⟩
    | succ j hj ih =>
      obtain ⟨b,hb',hs'⟩ := atRow (j+1) (by omega) ht
      obtain ⟨u,v⟩ := ih (by omega)
      have hd : 2^L*B^j ∣ 2^L*B^(j+1) :=
        mul_dvd_mul (dvd_refl _) (pow_dvd_pow _ (by omega))
      have hw' : B^j+B^(j+1) ≤ 3*(2^L*B^j) := by
        calc
          _ = (B+1)*B^j := by ring
          _ ≤ (3*2^L)*B^j := Nat.mul_le_mul_right _ hw
          _ = _ := by ring
      rw [short_equal u hb' (by positivity) (by positivity) hd (by omega)]
      exact ⟨hb',hs'⟩
  exact (same n hmn le_rfl).1

/-- Agreement through n shadows every observation from m+2 through n-L. -/
theorem integer_to_interval (hb : 2 ∣ B) (hp : 0 < B)
    (hn : L ≤ n) (hc : close x B m n) : missed x B L (m+2) (n-L) := by
  obtain ⟨a,hs,ha⟩ := hc
  intro j hj ht h hi
  have h2 := Nat.le_of_dvd hp hb
  have hd : 2^h*B^j ∣ B^n :=
    dvd_trans (mul_dvd_mul (pow_dvd_pow_of_dvd hb h) (dvd_refl (B^j)))
      (by rw [← pow_add]; exact pow_dvd_pow B (by omega))
  refine ⟨a,ha.down (by positivity) (by positivity) hd,?_⟩
  calc
    _ ≤ 3*B^m := Nat.mul_le_mul_left _ hs
    _ ≤ B^2*B^m := Nat.mul_le_mul_right _ (by
      have e := Nat.pow_le_pow_left h2 2
      omega)
    _ = B^(m+2) := by ring
    _ ≤ B^j := pow_le_pow_right₀ (by omega) hj
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)

/-- The gap and approximation tests have the same slopes, with strict
    endpoint conventions inherited from the open middle third. -/
theorem excess_iff (x : Profile) (P Q : ℕ) (hb : 2 ∣ B) (hp : 0 < B)
    (hw : B < 3*2^L) :
    excess (missed x B L) P Q ↔ excess (close x B) P Q := by
  constructor
  · intro hv J D
    obtain ⟨K,hK⟩ := interval_to_integer x hb hp hw
    obtain ⟨m,n,hm,hn,hg,h⟩ := hv (max K J) D
    obtain ⟨a,hs,ha⟩ := hK m n (by omega) (by omega) h
    exact ⟨m,n,by omega,hn,hg,a,by omega,
      ha.down (by positivity) (by positivity) (dvd_mul_left _ _)⟩
  · intro hv J D
    obtain ⟨m,n,hm,hn,hg,h⟩ := hv J (D + P*2 + Q*L + L + 2)
    refine ⟨m+2,n-L,by omega,by omega,?_,integer_to_interval hb hp (by omega) h⟩
    rw [Nat.mul_add,Nat.mul_sub_left_distrib]
    omega

end LocalTransfer.Dyadic.Profile.Gaps
