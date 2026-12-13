module
public import TwoPrimeWindows.MiddleStrip

/-!
# Seven exceptions for the three open cells

A finite covering argument on 432 times any scale. The bound on a
representative modulo 72 times that scale is strictly below one sixth
of its modulus. Only integer inequalities and divisibility are used.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile

variable {x : Profile} {m n : ℕ} {a b r : ℤ}

/-- The residue is outside the open arc (2/3,1). -/
def low (x : Profile) (n : ℕ) : Prop :=
  ∃ a : ℤ, x.represents n a ∧ 0 ≤ a ∧ 3*a ≤ 2*(n:ℤ)

/-- A whole grid measured from the origin. -/
def missesHigh (x : Profile) : Prop :=
  ∀ i j : ℕ, x.low (2^i * 3^j)

theorem low.step (h : x.low m) (hr : x.represents m r) (k : ℤ)
    (lt : r < (k+1)*(m:ℤ)) : 3*r ≤ (3*k+2)*(m:ℤ) := by
  obtain ⟨a,ha,h0,h₁⟩ := h
  obtain ⟨u,hu⟩ := hr.diff ha
  have e : (k+1)*(m:ℤ) = (m:ℤ)*k+m := by ring
  have d : (3*k+2)*(m:ℤ) = 3*((m:ℤ)*k)+2*m := by ring
  have hu' : u ≤ k := by
    by_contra! hh
    have hz := mul_le_mul_of_nonneg_left (show k+1 ≤ u by omega)
      (Int.natCast_nonneg m)
    rw [mul_comm (m:ℤ) (k+1)] at hz
    omega
  have := mul_le_mul_of_nonneg_left hu' (Int.natCast_nonneg m)
  omega

private lemma grid_step {N : ℕ} (hn : 0<N) (h : x.missesHigh)
    (he : ∃ v : ℕ, N = 6^v) (hr : x.represents (432*N) r)
    (m : ℕ) (hm : 0 < m) (hd : m ∣ 432)
    (a b : ℕ) (hab : m = 2^a*3^b) (k : ℤ) :
    r < (k+1)*m*(N:ℤ) → 3*r ≤ (3*k+2)*m*(N:ℤ) := by
  have hl : x.low (m*N) := by
    obtain ⟨v,rfl⟩ := he
    have eq : m*6^v = 2^(a+v)*3^(b+v) := by
      rw [hab, pow_add, pow_add, show (6:ℕ)=2*3 by decide, mul_pow]
      ring
    rw [eq]
    exact h _ _
  have hz := hr.down (mul_pos hm hn) (by positivity) (Nat.mul_dvd_mul_right hd N)
  have hh := hl.step hz k
  push_cast at hh
  simpa only [mul_assoc] using hh

/-- A representative at 432*N is forced into one of five short intervals. -/
private theorem squeeze (h : x.missesHigh) (v : ℕ) (N : ℕ) (he : N = 6^v)
    (hr : x.represents (432*N) r) (h0 : 0 ≤ r) (h1 : r ≤ 288*(N:ℤ)) :
    ∃ k : ℤ, 0 ≤ r - k*(72*N) ∧ r - k*(72*N) < 12*(N:ℤ) := by
  have hn : 0 < N := he ▸ (by positivity : (0:ℕ) < 6^v)
  have hstep := grid_step hn h ⟨v,he⟩ hr
  by_cases e4 : r = 288*(N:ℤ)
  · exact ⟨4,by omega,by omega⟩
  have h144 := hstep 144 (by decide) (by decide) 4 2 (by decide) 1 (by omega)
  have h27 := hstep 27 (by decide) (by decide) 0 3 (by decide) 8 (by omega)
  have h48 := hstep 48 (by decide) (by decide) 4 1 (by decide) 4 (by omega)
  by_cases e3 : 216*(N:ℤ) ≤ r
  · exact ⟨3,by omega,by omega⟩
  have h216 := hstep 216 (by decide) (by decide) 3 3 (by decide) 0 (by omega)
  by_cases e2 : r = 144*(N:ℤ)
  · exact ⟨2,by omega,by omega⟩
  have h144' := hstep 144 (by decide) (by decide) 4 2 (by decide) 0 (by omega)
  have h108 := hstep 108 (by decide) (by decide) 2 3 (by decide) 0 (by omega)
  by_cases e1 : r = 72*(N:ℤ)
  · exact ⟨1,by omega,by omega⟩
  have h72 := hstep 72 (by decide) (by decide) 3 2 (by decide) 0 (by omega)
  have h54 := hstep 54 (by decide) (by decide) 1 3 (by decide) 0 (by omega)
  have h48' := hstep 48 (by decide) (by decide) 4 1 (by decide) 0 (by omega)
  have h36 := hstep 36 (by decide) (by decide) 2 2 (by decide) 0 (by omega)
  have h27' := hstep 27 (by decide) (by decide) 0 3 (by decide) 0 (by omega)
  have h24 := hstep 24 (by decide) (by decide) 3 1 (by decide) 0 (by omega)
  have h18 := hstep 18 (by decide) (by decide) 1 2 (by decide) 0 (by omega)
  have h16 := hstep 16 (by decide) (by decide) 4 0 (by decide) 0 (by omega)
  exact ⟨0,by omega,by omega⟩

theorem missesHigh.small (h : x.missesHigh) (v : ℕ) :
    ∃ a : ℤ, x.represents (72*6^v) a ∧ 0 ≤ a ∧ a < 12*(6:ℤ)^v := by
  have hl : x.low (432*6^v) := by
    rw [show (432:ℕ)*6^v = 2^(4+v)*3^(3+v) by
      rw [pow_add,pow_add,show (6:ℕ)=2*3 by decide, mul_pow]
      ring]
    exact h _ _
  obtain ⟨r,hr,h0,h₁⟩ := hl
  push_cast at h₁
  obtain ⟨k,hk,hk'⟩ := squeeze h v (6^v) rfl hr h0 (by push_cast; omega)
  push_cast at hk hk'
  refine ⟨_,?_,hk,hk'⟩
  have hz := hr.down (m:=72*6^v) (by positivity) (by positivity)
    (Nat.mul_dvd_mul_right (by decide : 72 ∣ 432) _)
  have hd : ((72*6^v:ℕ):ℤ) ∣ k*(72*(6:ℤ)^v) := by
    push_cast
    exact dvd_mul_left _ _
  unfold represents at *
  rw [sub_right_comm]
  exact dvd_sub hz hd

#print axioms missesHigh.small
end LocalTransfer.Dyadic.Profile
