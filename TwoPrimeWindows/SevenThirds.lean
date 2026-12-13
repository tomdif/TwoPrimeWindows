module
public import TwoPrimeWindows.SevenStable

/-! # Every open third on the entire 2,3 grid, endpoints excluded -/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile

variable {x : Profile} {a : ℤ} {p : ℕ}

def reflected (x : Profile) : Profile where
  value n := -x.value n
  agree := by
    intro m n hm hn d
    rw [neg_sub_neg]
    exact dvd_sub_comm.mp (x.agree hm hn d)

lemma reflected_repr (n : ℕ) :
    x.reflected.represents n a ↔ x.represents n (-a) := by
  change (n:ℤ) ∣ a - -x.value n ↔ (n:ℤ) ∣ -a-x.value n
  rw [show -a - x.value n = -(a - -x.value n) by ring]
  exact dvd_neg.symm

lemma reflected_common :
    x.reflected.common 6 a ↔ x.common 6 (-a) :=
  forall_congr' fun _ => reflected_repr _

def missesCenter (x : Profile) (p : ℕ) : Prop :=
  ∀ i j : ℕ, x.outside (2^i*p^j)

private lemma all_doubles (h : x.missesCenter p) (v : ℕ) :
    x.represents (2^v) 0 := by
  have hh (i : ℕ) : x.inArc (2^i*1) := by
    obtain ⟨z,hz,hs⟩ := h i 0
    rw [pow_zero] at hz hs
    refine ⟨_,hz,hs.lt_of_ne ?_⟩
    intro e
    have hd : 3 ∣ 2^i*1 := ⟨_,e.symm⟩
    rw [mul_one] at hd
    exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
  obtain ⟨z,hz,hs⟩ := row_end (n:=1) (L:=v) fun i _ => hh i
  have e : z=0 := by omega
  simpa [e] using hz

theorem missesCenter_iff (hp : 0<p) : x.missesCenter p ↔ x.common (2*p) 0 := by
  constructor
  · intro h
    have hs : x.strip (2*p) (2*p) := by
      refine ⟨0,fun j _ i _ => ?_⟩
      change x.outside (2^i * (2*p)^j)
      rw [mul_pow,← mul_assoc,← pow_add]
      exact h _ _
    have hw : 2*p < 3*2^(2*p) := by
      have := (2*p).lt_two_pow_self
      omega
    obtain ⟨a,ha,_⟩ :=
      (strip_iff (dvd_mul_right 2 p) (by positivity) hw).mp hs
    have he : a=0 := agree_dyadic (x:=x)
      (fun i => (ha i).down (by positivity) (by positivity)
        (pow_dvd_pow_of_dvd (dvd_mul_right 2 p) _)) (all_doubles h)
    exact he ▸ ha
  · intro h i j
    refine ⟨0,(h (i+j)).down (by positivity) (by positivity) ?_,by simp⟩
    rw [pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (dvd_mul_right 2 p) _)
      (pow_dvd_pow_of_dvd (dvd_mul_left p 2) _)

/-- Missing one of the last, middle or first open thirds, respectively. -/
def missesThird (x : Profile) : Prop :=
  x.missesHigh ∨ x.missesCenter 3 ∨ x.reflected.missesHigh

theorem seven_iff : x.missesThird ↔
    ∃ a : ℤ, x.common 6 a ∧ (a.natAbs ≤ 2 ∨ a.natAbs = 4) := by
  rw [missesThird,missesHigh_iff,missesHigh_iff,missesCenter_iff (by decide : 0<3)]
  constructor
  · rintro (⟨a,h,ha⟩ | h | ⟨a,h,ha⟩)
    · exact ⟨a,h,by omega⟩
    · exact ⟨0,h,by decide⟩
    · exact ⟨-a,reflected_common.mp h,by omega⟩
  · rintro ⟨a,h,ha⟩
    rcases le_total 0 a with h0|h0
    · exact Or.inl ⟨a,h,by omega⟩
    · exact Or.inr (Or.inr ⟨-a,reflected_common.mpr (by simpa using h),by omega⟩)

#print axioms missesCenter_iff
#print axioms seven_iff
end LocalTransfer.Dyadic.Profile
