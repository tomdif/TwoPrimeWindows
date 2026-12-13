module
public import TwoPrimeWindows.MiddleHidden

/-!
# Propagating a small representative through a block

Read Q, Q/s, ..., Q/s^(d-1) for Q = R*A and
R = 1 + (s^d - 1)/(s - 1). The probe excludes only the open
central interval. Endpoints are retained in the digit argument.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Radix

def outsideAt (x : Profile) (s m : ℕ) :=
  ∃ a : ℤ, x.represents m a ∧ -(m:ℤ) ≤ s*a ∧ s*a ≤ m

def test (s Q d : ℕ) (b : ℤ) :=
  ∀ i : ℕ, i < d → ∃ k : ℤ,
    -(Q:ℤ) ≤ s*((s:ℤ)^i*b-k*Q) ∧ s*((s:ℤ)^i*b-k*Q) ≤ Q

def sum (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => s^d + sum s d

theorem identity (s d : ℕ) :
    ((s:ℤ)-1)*(sum s d:ℤ) = (s:ℤ)^d-1 := by
  induction d with
  | zero => simp [sum]
  | succ d ih =>
    rw [sum, Int.natCast_add, Int.natCast_pow, mul_add,ih,pow_succ]
    ring

variable {s Q d A R : ℕ} {b a : ℤ}

lemma split_digit (hs : 3 ≤ s) (hq : 0 < Q)
    (hb : 0 ≤ b) (hu : b ≤ Q) (ht : test s Q (d+1) b) :
    ∃ e : ℤ, (e=0 ∨ e=1) ∧
      0 ≤ s*b-((s:ℤ)-1)*e*Q ∧ s*b-((s:ℤ)-1)*e*Q ≤ Q := by
  obtain ⟨k,h₁,h₂⟩ := ht 0 (by omega)
  rw [pow_zero,one_mul] at h₁ h₂
  have sq : (3:ℤ) ≤ s := by omega
  have pos : (0:ℤ) < Q := by omega
  by_cases h : k ≤ 0
  · refine ⟨0,.inl rfl,?_⟩
    simp only [mul_zero,zero_mul,sub_zero]
    have hneg := mul_nonpos_of_nonpos_of_nonneg h pos.le
    exact ⟨mul_nonneg (by omega) hb, le_trans
      (mul_le_mul_of_nonneg_left (show b ≤ b - k*Q by omega) (by omega : (0:ℤ) ≤ s)) h₂⟩
  · refine ⟨1,.inr rfl,?_⟩
    have hk := mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) pos.le
    have hl := mul_le_mul_of_nonneg_left (show b - k*Q ≤ b - Q by omega) (by omega : (0:ℤ) ≤ s)
    have hx := mul_le_mul_of_nonneg_left hu (by omega : (0:ℤ) ≤ s)
    constructor <;> linarith

/-- A surviving base-s prefix uses only the two extreme digits. -/
lemma digits (hs : 3 ≤ s) (hq : 0 < Q) (ht : test s Q d b)
    (hb : 0 ≤ b) (hu : b ≤ Q) :
    ∃ u : ℤ, 0 ≤ u ∧ u ≤ sum s d ∧
      0 ≤ (s:ℤ)^d*b-((s:ℤ)-1)*u*Q ∧ (s:ℤ)^d*b-((s:ℤ)-1)*u*Q ≤ Q := by
  induction d generalizing b with
  | zero => exact ⟨0,by simp [sum,hb,hu]⟩
  | succ d ih =>
    obtain ⟨e,he,hv,hw⟩ := split_digit hs hq hb hu ht
    have tt : test s Q d (s*b-((s:ℤ)-1)*e*Q) := by
      intro i hi
      obtain ⟨k,hk⟩ := ht (i+1) (by omega)
      refine ⟨k-(s:ℤ)^i*((s:ℤ)-1)*e,?_⟩
      rw [show (s:ℤ)^i*(s*b-((s:ℤ)-1)*e*Q) -
        (k-(s:ℤ)^i*((s:ℤ)-1)*e)*Q = (s:ℤ)^(i+1)*b-k*Q by ring]
      exact hk
    obtain ⟨u,h₁,h₂,h₃,h₄⟩ := ih tt hv hw
    refine ⟨(s:ℤ)^d*e+u,?_,?_,?_⟩
    · rcases he with h|h <;> rw [h] <;> simp <;> positivity
    · rw [sum,Int.natCast_add,Int.natCast_pow]
      rcases he with h|h <;> rw [h] <;> simp <;> linarith [show 0 ≤ (s:ℤ)^d by positivity]
    · rw [show (s:ℤ)^(d+1)*b-((s:ℤ)-1)*((s:ℤ)^d*e+u)*Q =
        (s:ℤ)^d*(s*b-((s:ℤ)-1)*e*Q)-((s:ℤ)-1)*u*Q by ring]
      exact ⟨h₃,h₄⟩

theorem from_readings {x : Profile} (hpQ : 0 < Q) (hb : x.represents Q b)
    (hr : ∀ i < d, ∃ m : ℕ, Q=s^i*m ∧ outsideAt x s m) : test s Q d b := by
  intro i hi
  obtain ⟨m,hm,v,hv,hl,hu⟩ := hr i hi
  have dd : (m:ℤ) ∣ (Q:ℤ) := by rw [hm, Int.natCast_mul]; exact dvd_mul_left _ _
  have hq : (m:ℤ) ∣ b-v := by
    have eq : (m:ℤ) ∣ x.value Q - x.value m := by
      have hp : 0 < m := by
        by_contra! hm'
        rw [show m = 0 by omega, mul_zero] at hm
        omega
      exact x.agree hp hpQ (by rw [hm];exact dvd_mul_left _ _)
    simpa using dvd_sub (dvd_add (dvd_trans dd hb) eq) hv
  obtain ⟨k,hk⟩ := hq
  refine ⟨k,?_⟩
  rw [hm, Int.natCast_mul, Int.natCast_pow]
  have H : (s:ℤ)^i*b - k*((s:ℤ)^i*m) = (s:ℤ)^i*v := by
    rw [show b = m*k+v by omega]
    ring
  rw [H]
  have hh : 0 ≤ (s:ℤ)^i := by positivity
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hl hh, mul_le_mul_of_nonneg_left hu hh]


/-- The two end cylinders are the only ones above a sufficiently short arc. -/
lemma ends_scaled {f D T m r n u x y : ℤ} (hd : 1 ≤ D) (hm : 0 < m) (hr : r=f*T+1)
    (h0 : 0 ≤ u) (h1 : u ≤ T) (ha : -m < D*x) (hb : D*x < m)
    (hz : y-x=m*n)
    (hl : u*m ≤ D*(y-f*u*m)) (hu : D*(y-f*u*m) ≤ D*m-(T-u)*m) :
    r*m ∣ y-x := by
  have hdz : D*(y-f*u*m) = D*x + (n-f*u)*(D*m) := by
    rw [show y = m*n+x by omega]
    ring
  have hdm := mul_le_mul_of_nonneg_right hd hm.le
  rw [one_mul] at hdm
  have hm0 := mul_nonneg h0 hm.le
  have hm1 := mul_nonneg (sub_nonneg.mpr h1) hm.le
  have hn : f*u ≤ n := by
    by_contra! hc
    have hh := mul_le_mul_of_nonneg_right (show n-f*u ≤ -1 by omega) (by omega : 0 ≤ D*m)
    rw [neg_one_mul] at hh
    omega
  have hp : n ≤ f*u+1 := by
    by_contra! hc
    have hh := mul_le_mul_of_nonneg_right (show 2 ≤ n-f*u by omega) (by omega : 0 ≤ D*m)
    omega
  rcases eq_or_lt_of_le hn with he|he
  · have hh : u = 0 := by
      rw [← he,sub_self,zero_mul] at hdz
      by_contra h
      have hx := mul_le_mul_of_nonneg_right (show 1 ≤ u by omega) hm.le
      rw [one_mul] at hx
      omega
    rw [hz,← he,hh,mul_zero,mul_zero]
    exact dvd_zero _
  · have heq : n-f*u = 1 := by omega
    rw [heq,one_mul] at hdz
    have hh : u = T := by
      by_contra h
      have hx := mul_le_mul_of_nonneg_right (show 1 ≤ T-u by omega) hm.le
      rw [one_mul] at hx
      omega
    rw [hz,show n = r by rw [hr,← hh]; omega,mul_comm]

lemma ends {D T m r n u x y : ℤ} (hd : 1 ≤ D) (hm : 0 < m) (hr : r=T+1)
    (h0 : 0 ≤ u) (h1 : u ≤ T) (ha : -m < D*x) (hb : D*x < m)
    (hz : y-x=m*n)
    (hl : u*m ≤ D*(y-u*m)) (hu : D*(y-u*m) ≤ D*m-(T-u)*m) :
    r*m ∣ y-x := by
  apply ends_scaled (f:=1) hd hm (by simpa using hr) h0 h1 ha hb hz
  · simpa using hl
  · simpa using hu

lemma unique_residue (hs : 3 ≤ s) (hp : 0<A) (hR : R = sum s d + 1)
    (hQ : Q=R*A) (ht : test s Q d b) (hb : 0 ≤ b) (hu : b ≤ Q)
    (ha : -(A:ℤ) < (s:ℤ)^d*a) (ha' : (s:ℤ)^d*a < A)
    (hz : (A:ℤ) ∣ b-a) : (Q:ℤ) ∣ b-a := by
  have hq : 0<Q := by rw [hQ,hR]; positivity
  obtain ⟨u,h0,h1,hl,hh⟩ := digits hs hq ht hb hu
  obtain ⟨n,hn⟩ := hz
  have he : ((s:ℤ)-1)*R = (s:ℤ)^d + ((s:ℤ)-2) := by
    rw [hR,Int.natCast_add,Int.natCast_one,mul_add, identity]
    ring
  have h2 : ((s:ℤ)-2)*(sum s d:ℤ) + R = (s:ℤ)^d := by
    rw [hR,Int.natCast_add,Int.natCast_one]
    linarith only [identity s d]
  have hr : (R:ℤ) = ↑(sum s d)+1 := by omega
  rw [hQ, Int.natCast_mul] at hl hh ⊢
  have hp' : (0:ℤ) < A := by omega
  have hd : (1:ℤ) ≤ (s:ℤ)^d := one_le_pow₀ (by omega)
  apply ends hd hp' hr h0 h1 ha ha' hn
  · have hx := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ (s:ℤ)-2 by omega)
      (mul_nonneg h0 hp'.le)
    linarith only [hl,hx,congrArg (fun z : ℤ => z*u*A) he]
  · have hx := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ (s:ℤ)-2 by omega)
      (mul_nonneg (sub_nonneg.mpr h1) hp'.le)
    linarith only [hh,hx,congrArg (fun z : ℤ => z*u*A) he,
      congrArg (fun z : ℤ => z*A) h2]

/-- Lifting one small representative by a whole block of tests. -/
theorem propagate {x : Profile} (hs : 3 ≤ s) (hp : 0<A)
    (hR : R = sum s d + 1) (hQ : Q=R*A) (hx : x.represents A a)
    (ha : -(A:ℤ) < (s:ℤ)^d*a) (ha' : (s:ℤ)^d*a < A)
    (hr : ∀ i < d, ∃ m : ℕ, Q=s^i*m ∧ outsideAt x s m) :
    x.represents Q a := by
  have hq : 0 < Q := by rw [hQ,hR]; positivity
  have hqi : (0:ℤ) < Q := by omega
  let b := x.value Q % (Q:ℤ)
  have hb : x.represents Q b := by
    unfold represents b
    rw [Int.emod_def]
    exact ⟨-(x.value Q / (Q:ℤ)),by ring⟩
  have hm := (hb.down hp hq (by rw [hQ];exact dvd_mul_left _ _)).diff hx
  have hd := unique_residue hs hp hR hQ (from_readings hq hb hr)
    (Int.emod_nonneg _ hqi.ne') (Int.emod_lt_of_pos _ hqi).le ha ha' hm
  unfold represents
  simpa using dvd_sub hb hd

#print axioms propagate

end LocalTransfer.Dyadic.Profile.Radix
