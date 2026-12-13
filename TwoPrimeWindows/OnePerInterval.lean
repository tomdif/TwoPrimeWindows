module
public import TwoPrimeWindows.DyadicSchedule

/-!
# One fixed sequence of actual moduli, with a full two-sided criterion
-/
@[expose] public noncomputable section
namespace LocalTransfer.Dyadic.Profile.Schedule

lemma index_below (i : ℕ) : i ≤ start i := by
  induction i with
  | zero => simp
  | succ i hi => rw [start];omega

lemma increasing {i j : ℕ} (h : i ≤ j) : start i ≤ start j := by
  induction j,h using Nat.le_induction with
  | base => rfl
  | succ j _ ih => rw [start];omega

lemma covering (r : ℕ) : ∃ i, r < start (i+1) :=
  ⟨r,lt_of_lt_of_le (Nat.lt_succ_self _) (index_below _)⟩

def index (r : ℕ) := Nat.find (covering r)

lemma bracket (r : ℕ) : start (index r) ≤ r ∧ r < start (index r+1) := by
  refine ⟨?_,Nat.find_spec (covering r)⟩
  cases hi : index r with
  | zero => simp [start]
  | succ i =>
    apply le_of_not_gt
    exact Nat.find_min (covering r) (m:=i) (by change i < index r; omega)

lemma index_eq {i h : ℕ} (hh : h ≤ i) : index (start i+h) = i := by
  have ha : index (start i+h) ≤ i := Nat.find_min' (covering (start i+h)) (by
    rw [start]; omega)
  have hb := (bracket (start i+h)).2
  by_contra! he
  have := increasing (show index (start i+h)+1 ≤ i by omega)
  omega

def sample (r : ℕ) := 2^(r-start (index r))*base (index r)

theorem reading {i h : ℕ} (hh : h ≤ i) :
    sample (start i+h) = 2^h*base i := by
  simp only [sample,index_eq hh,Nat.add_sub_cancel_left]

theorem locator (r : ℕ) : 2^r ≤ sample r ∧ sample r < 2^(r+1) := by
  have ⟨lo,hi⟩ := bracket r
  rw [start] at hi
  have h := address (show r-start (index r) ≤ index r by omega)
  rw [Nat.add_sub_of_le lo] at h
  exact h

theorem one_per_interval (r t : ℕ) :
    (2^r ≤ sample t ∧ sample t < 2^(r+1)) ↔ t = r := by
  constructor
  · rintro ⟨lo,hi⟩
    have ht := locator t
    obtain hr|hr|hr := lt_trichotomy t r
    · have := Nat.pow_le_pow_right (by decide : 0<2) (show t+1≤r by omega)
      omega
    · assumption
    · have := Nat.pow_le_pow_right (by decide : 0<2) (show r+1≤t by omega)
      omega
  · rintro rfl
    exact locator _

theorem integer_iff {x : Profile} :
    (∃ R, ∀ r ≥ R, x.outside (sample r)) ↔ ∃! a : ℤ, x.ordinary a := by
  rw [← test]
  constructor
  · rintro ⟨R,hR⟩
    refine ⟨R,fun i hi h hh => ?_⟩
    change h ≤ i at hh
    rw [← reading hh]
    exact hR _ ((hi.trans (index_below i)).trans (by omega))
  · rintro ⟨I,hI⟩
    refine ⟨start I,fun r hr => ?_⟩
    have ⟨lo,hi⟩ := bracket r
    have h : I ≤ index r := by
      by_contra! he
      have := increasing (show index r+1 ≤ I by omega)
      omega
    rw [start] at hi
    exact hI (index r) h (r-start (index r)) (by change _ ≤ index r;omega)

theorem infinite_returns {x : Profile} (hx : ¬∃ z, x.ordinary z) :
    ∀ R, ∃ r ≥ R, ∀ a : ℤ, x.represents (sample r) a → sample r < 3*a.natAbs := by
  have h : ¬∃ R, ∀ r ≥ R, x.outside (sample r) :=
    fun hz => hx (integer_iff.mp hz).exists
  unfold outside at h
  push Not at h
  exact h

#print axioms one_per_interval
#print axioms integer_iff
#print axioms infinite_returns
end LocalTransfer.Dyadic.Profile.Schedule
