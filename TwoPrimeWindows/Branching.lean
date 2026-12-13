module
public import TwoPrimeWindows.MiddleHidden

/-!
# Exact row branching for a general central interval

Let the present row start at N and end at C N. The next row starts at
R N. The center bound is strict, with radius 1/s. Short representatives
at the next level form an interval of integer jumps independent of N
and of the magnitude of the old nonzero representative.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Rows

/-- Number of choices, including the unchanged representative. -/
def degree (s C R : ℕ) := R / (s*C) + (R-1) / (s*C) + 1

def small (s N : ℕ) (a : ℤ) := -(N:ℤ) < (s:ℤ)*a ∧ (s:ℤ)*a < N

def jumps (s C R : ℕ) :=
  {k : ℤ // -(R:ℤ) ≤ ((s*C:ℕ):ℤ) * k ∧ ((s*C:ℕ):ℤ) * k < R}

def children (s C R N : ℕ) (a : ℤ) :=
  {b : ℤ // ((C*N:ℕ):ℤ) ∣ b-a ∧ small s (R*N) b}

variable {s C R N : ℕ} {a : ℤ}

theorem rigid_iff (hs : 0 < s) (hc : 0 < C) : degree s C R = 1 ↔ R < s*C := by
  unfold degree
  constructor
  · intro h
    have he : R / (s*C) = 0 := Nat.eq_zero_of_add_eq_zero_right (Nat.succ.inj h)
    by_contra! he'
    have := Nat.div_pos he' (mul_pos hs hc)
    omega
  · intro h
    rw [Nat.div_eq_of_lt h,Nat.div_eq_of_lt (show R-1 < s*C by omega)]

lemma jump_iff (hs : 0<s) (hc : 0<C) (hr : 0<R) (k : ℤ) :
    (-(R:ℤ) ≤ ((s*C:ℕ):ℤ)*k ∧ ((s*C:ℕ):ℤ)*k < R) ↔
      -(↑(R/(s*C)):ℤ) ≤ k ∧ k ≤ ↑((R-1)/(s*C)) := by
  have hp : (0:ℤ) < ↑(s*C) := by positivity
  rw [Int.natCast_ediv, Int.natCast_ediv, Int.ofNat_sub hr,
    neg_le (a := (↑R:ℤ) / ↑(s*C:ℕ)), Int.le_ediv_iff_mul_le hp, Int.le_ediv_iff_mul_le hp,
    neg_mul, mul_comm k]
  omega

/-- The orientation of the interval matters at exact equality. -/
def jumpEquiv (hs : 0<s) (hc : 0<C) (hr : 0<R) :
    Fin (degree s C R) ≃ jumps s C R where
  toFun i := ⟨(i.val:ℤ) - ↑(R/(s*C)), by
    apply (jump_iff hs hc hr _).2
    have hi := i.isLt
    unfold degree at hi
    omega⟩
  invFun k := ⟨(k.val + ↑(R/(s*C))).toNat, by
    have := (jump_iff hs hc hr _).1 k.property
    unfold degree
    omega⟩
  left_inv i := by
    apply Fin.ext
    simp
  right_inv k := by
    apply Subtype.ext
    have := (jump_iff hs hc hr _).1 k.property
    change (↑(k.val + ↑(R/(s*C))).toNat:ℤ) - ↑(R/(s*C)) = k.val
    rw [Int.toNat_of_nonneg (by omega)]
    ring

lemma offset {N R : ℕ} {x t : ℤ} (hx : 0 < x) (hn : x < N) :
    (-(↑(R*N):ℤ) < x + t*N ∧ x + t*N < ↑(R*N)) ↔
      -(R:ℤ) ≤ t ∧ t < R := by
  have hn' : (0:ℤ) < ↑N := by omega
  rw [Int.natCast_mul]
  constructor
  · rintro ⟨u,v⟩
    constructor
    · by_contra! h
      have hh := mul_le_mul_of_nonneg_right
        (show t+1 ≤ -(R:ℤ) by omega) hn'.le
      rw [neg_mul,add_mul,one_mul] at hh
      omega
    · by_contra! h
      have hh := mul_le_mul_of_nonneg_right h hn'.le
      omega
  · rintro ⟨u,v⟩
    have hu := mul_le_mul_of_nonneg_right u hn'.le
    have hv := mul_le_mul_of_nonneg_right (show t+1 ≤ (R:ℤ) by omega) hn'.le
    rw [neg_mul] at hu
    rw [add_mul,one_mul] at hv
    omega

lemma child_iff {k : ℤ} (h : 0 < (s:ℤ)*a) (ha : small s N a) :
    small s (R*N) (a + ↑(C*N)*k) ↔
      -(R:ℤ) ≤ ((s*C:ℕ):ℤ)*k ∧ ((s*C:ℕ):ℤ)*k < R := by
  unfold small
  rw [show (s:ℤ)*(a + ↑(C*N)*k) = s*a + (↑(s*C)*k)*N by push_cast;ring]
  exact offset h ha.2

noncomputable def childrenPos (hc : 0 < C) (h : 0 < (s:ℤ)*a) (ha : small s N a) :
    jumps s C R ≃ children s C R N a := by
  have hn : (0:ℤ) < N := lt_trans h ha.2
  have hN : 0 < N := by omega
  let f : jumps s C R → children s C R N a :=
    fun k => ⟨a + ↑(C*N)*k.val, by
      refine ⟨?_,(child_iff h ha).2 k.property⟩
      simp⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro i j e
    have E : a + ↑(C*N)*i.val = a + ↑(C*N)*j.val := congrArg Subtype.val e
    exact Subtype.ext (mul_left_cancel₀ (by positivity : (↑(C*N):ℤ) ≠ 0)
      (add_left_cancel E))
  · rintro ⟨b,hb,hs⟩
    obtain ⟨k,hk⟩ := hb
    have he : b = a + ↑(C*N)*k := by omega
    subst b
    exact ⟨⟨k,(child_iff h ha).1 hs⟩,rfl⟩

def reflect (s C R N : ℕ) (a : ℤ) :
    children s C R N (-a) ≃ children s C R N a where
  toFun := fun c => ⟨-c.val,by
    have hb := c.property.1
    have hs := c.property.2
    refine ⟨?_,?_⟩
    · rw [show -c.val-a = -(c.val- -a) by ring]
      exact dvd_neg.mpr hb
    · unfold small at *
      rw [mul_neg]
      omega⟩
  invFun := fun c => ⟨-c.val,by
    have hb := c.property.1
    have hs := c.property.2
    refine ⟨?_,?_⟩
    · rw [show -c.val- -a = -(c.val-a) by ring]
      exact dvd_neg.mpr hb
    · unfold small at *
      rw [mul_neg]
      omega⟩
  left_inv := by rintro ⟨b,u,v⟩; exact Subtype.ext (neg_neg b)
  right_inv := by rintro ⟨b,u,v⟩; exact Subtype.ext (neg_neg b)

/-- Every nonzero interior representative has exactly degree s C R children. -/
noncomputable def branchEquiv (hs : 0<s) (hc : 0<C) (hr : 0<R)
    (ha : small s N a) (hz : a ≠ 0) :
    Fin (degree s C R) ≃ children s C R N a := by
  refine (jumpEquiv hs hc hr).trans ?_
  by_cases h : a < 0
  · have hn : small s N (-a) := by
      unfold small at *
      rw [mul_neg]
      omega
    exact (childrenPos hc (mul_pos (by positivity) (neg_pos.mpr h)) hn).trans
      (reflect s C R N a)
  · have hp : 0 < a := by omega
    exact childrenPos hc (by positivity) ha

theorem children_nonzero (hs : 0<s) (hc : 0<C) (ha : small s N a) (hz : a ≠ 0)
    (b : children s C R N a) : b.val ≠ 0 := by
  intro h
  have hd := b.property.1
  rw [h,zero_sub,dvd_neg] at hd
  have le := Int.natAbs_le_of_dvd_ne_zero hd hz
  rw [Int.natAbs_natCast] at le
  have hu : N ≤ C*N := Nat.le_mul_of_pos_left _ hc
  have hq := Nat.le_mul_of_pos_left a.natAbs hs
  have hm : ((s:ℤ)*a).natAbs = s*a.natAbs := by simp [Int.natAbs_mul]
  unfold small at ha
  omega

#print axioms branchEquiv
#print axioms children_nonzero
#print axioms rigid_iff

end LocalTransfer.Dyadic.Profile.Rows
