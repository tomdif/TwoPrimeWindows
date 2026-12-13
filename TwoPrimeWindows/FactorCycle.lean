module
public import TwoPrimeWindows.FactorRates
public import TwoPrimeWindows.FactorObstruction

/-!
# A family of periodic tests for correction on the circle

A period consists of L copies of l, followed by h, b and b. The
orbit makes one integral turn per period in centered coordinates.
The choices testing selected and unselected positions use endpoints.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Factor.Scalar

structure Cycle where
  l : ℕ
  h : ℕ
  b : ℕ
  L : ℕ
  lo : 2 ≤ l
  mid : l ≤ h
  hi : h ≤ b
  big : 5 ≤ b

namespace Cycle

variable (c : Cycle) {i j : ℕ}

def N := c.L + 3

def η := 1/((c.h:ℝ)*(c.l:ℝ)^c.L)

def K := ((c.b:ℝ)^2-c.η)/3

def z := 1/((c.b:ℝ)^2-c.η)

def mul (i : ℕ) := if i < c.L then c.l else if i = c.L then c.h else c.b

def phase (i : ℕ) :=
  if i ≤ c.L then (c.l:ℝ)^i*c.η else if i = c.L+1 then (1:ℝ) else (c.b:ℝ)

def index (j : ℕ) := j % c.N

def word (c : Cycle) : ℕ → ℝ
  | 0 => c.η*c.z
  | n+1 => c.mul (c.index n) * word c n

def x (n : ℕ) (_ : Fin 1) := c.word n

def orbit : Orbit c.x c.b where
  scale := fun j => c.mul (c.index j)
  lo := by
    intro j
    have := c.lo
    have := c.mid
    have := c.hi
    unfold mul
    split_ifs <;> omega
  hi := by
    intro j
    have := c.mid
    have := c.hi
    unfold mul
    split_ifs <;> omega
  step := fun _ _ => rfl

lemma allowed {A : Finset ℕ} (hl : c.l ∈ A) (hh : c.h ∈ A) (hb : c.b ∈ A) (j : ℕ) :
    c.orbit.scale j ∈ A := by
  change c.mul (c.index j) ∈ A
  unfold mul
  split_ifs <;> assumption

lemma blo : (5:ℝ) ≤ c.b := by exact_mod_cast c.big
lemma llo : (2:ℝ) ≤ c.l := by exact_mod_cast c.lo
lemma hlo : (2:ℝ) ≤ c.h := by exact_mod_cast c.lo.trans c.mid
lemma bpos : (0:ℝ) < c.b := by linarith only [c.blo]
lemma hpos : (0:ℝ) < c.h := by linarith only [c.hlo]
lemma lpos : (0:ℝ) < c.l := by linarith only [c.llo]

lemma eta_pos : 0 < c.η := by
  have := c.hpos
  have := c.lpos
  unfold η
  positivity

lemma top : (c.l:ℝ)^c.L*c.η = 1/(c.h:ℝ) := by
  have := c.hpos
  have := c.lpos
  unfold η
  field_simp

lemma ramp (hi : i ≤ c.L) : (c.l:ℝ)^i*c.η ≤ 1/(c.h:ℝ) := by
  rw [← c.top]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith only [c.llo]) hi) c.eta_pos.le

lemma eta_le : c.η ≤ 1/2 := by
  have he := c.ramp (Nat.zero_le _)
  rw [pow_zero,one_mul] at he
  exact he.trans (one_div_le_one_div_of_le (by norm_num) c.hlo)

lemma denom : 0 < (c.b:ℝ)^2-c.η := by nlinarith only [c.blo,c.eta_le]
lemma zpos : 0 < c.z := one_div_pos.mpr c.denom
lemma turn : ((c.b:ℝ)^2-c.η)*c.z = 1 := mul_one_div_cancel c.denom.ne'
lemma target : c.K*c.z = 1/3 := by unfold K; linarith only [c.turn]

lemma phase_zero : c.phase 0 = c.η := by simp [phase]

lemma phase_top : c.phase c.L = 1/(c.h:ℝ) := by rw [phase,ite_eq_left le_rfl,c.top]

lemma phase_one : c.phase (c.L+1) = 1 := by simp [phase]
lemma phase_high : c.phase (c.L+2) = c.b := by simp [phase]

lemma phase_step (hi : i < c.L+2) : c.mul i * c.phase i = c.phase (i+1) := by
  by_cases hl : i < c.L
  · rw [mul,ite_eq_left hl,phase,ite_eq_left hl.le,phase,ite_eq_left (show i+1 ≤ c.L from hl),pow_succ']
    ring
  rcases (show i = c.L ∨ i = c.L+1 by omega) with rfl|rfl
  · rw [mul,ite_eq_right (lt_irrefl _),ite_eq_left rfl,c.phase_top,c.phase_one]
    exact mul_one_div_cancel c.hpos.ne'
  rw [mul,ite_eq_right (by omega),ite_eq_right (by omega),c.phase_one,c.phase_high,mul_one]

lemma index_le (j : ℕ) : c.index j ≤ c.L+2 := Nat.le_of_lt_succ (Nat.mod_lt _ (by
  unfold N; omega))

lemma index_step (hj : c.index j < c.L+2) : c.index (j+1) = c.index j + 1 := by
  rw [index,← Nat.mod_add_mod]
  change (c.index j + 1) % c.N = _
  exact Nat.mod_eq_of_lt (by unfold N; omega)

lemma index_end (hj : c.index j = c.L+2) : c.index (j+1) = 0 := by
  rw [index,← Nat.mod_add_mod,show j % c.N = c.L+2 from hj]
  exact Nat.mod_self _

lemma representative (j : ℕ) : ∃ m : ℤ, c.x j 0 = c.phase (c.index j)*c.z + m := by
  induction j with
  | zero => exact ⟨0,by simp [x,word,index,phase_zero]⟩
  | succ j ih =>
    obtain ⟨m,hm⟩ := ih
    rw [c.orbit.step,hm]
    change ∃ n : ℤ, (c.mul (c.index j):ℝ)*(c.phase (c.index j)*c.z + m) =
      c.phase (c.index (j+1))*c.z+n
    rcases (c.index_le j).eq_or_lt with he|he
    · refine ⟨1+(c.b:ℤ)*m,?_⟩
      rw [c.index_end he,he,c.phase_zero,c.phase_high,mul,ite_eq_right (by omega),
        ite_eq_right (by omega)]
      push_cast
      linarith only [c.turn]
    refine ⟨(c.mul (c.index j):ℤ)*m,?_⟩
    rw [c.index_step he,← c.phase_step he,Int.cast_mul,Int.cast_natCast]
    ring

/-- Normalized weights chosen when an index is selected or left out. -/
def gain (i : ℕ) := if i ≤ c.L then (c.l:ℝ)^i*c.η else if i = c.L+1 then 1 else c.η

def loss (i : ℕ) := if i < c.L then (c.l:ℝ)^(i+1)*c.η else if i = c.L then 1 else (c.b:ℝ)

lemma gain_ok : Admissible c.x c.z (fun j => c.gain (c.index j)) := by
  intro j
  rcases (c.index_le j).eq_or_lt with he|he
  · right
    have hh := c.representative (j+1)
    rw [c.index_end he,c.phase_zero] at hh
    simpa [gain,he] using hh
  left
  have hh : c.gain (c.index j) = c.phase (c.index j) := by
    unfold gain phase
    split_ifs <;> first | rfl | omega
  simpa only [hh] using c.representative j

lemma loss_ok : Admissible c.x c.z (fun j => c.loss (c.index j)) := by
  intro j
  rcases (c.index_le j).eq_or_lt with he|he
  · left
    have hh := c.representative j
    rw [he,c.phase_high] at hh
    simpa [loss,he] using hh
  right
  have hh := c.representative (j+1)
  rw [c.index_step he] at hh
  have hu : c.loss (c.index j) = c.phase (c.index j+1) := by
    unfold loss phase
    split_ifs <;> first | rfl | omega
  simpa only [hu] using hh

lemma gain_nonneg (i : ℕ) : 0 ≤ c.gain i := by
  have := c.eta_pos
  unfold gain
  split_ifs <;> positivity

lemma loss_le (i : ℕ) : c.loss i ≤ c.b := by
  unfold loss
  split
  next he =>
    apply (c.ramp (show i+1 ≤ c.L from he)).trans
    exact (one_div_le_one_div_of_le (by norm_num) c.hlo).trans (by linarith only [c.blo])
  split
  · linarith only [c.blo]
  exact le_rfl

def take (n : ℕ) (P : Finset ℕ) :=
  ∑ i ∈ range (n*c.N) ∩ P, c.gain (c.index i)

def leave (n : ℕ) (P : Finset ℕ) :=
  ∑ i ∈ range (n*c.N) \ P, c.loss (c.index i)

theorem necessary {P : Finset ℕ} {n : ℕ}
    (hc : Endpoints c.x (n*c.N) P) (hs : c.take n P ≤ c.K-c.b) : c.leave n P < c.K :=
  c.gain_ok.test c.loss_ok c.zpos c.target (fun _ => c.gain_nonneg _)
    (fun _ => c.loss_le _) hc hs

end Cycle

end Factor.Scalar

end
end TwoPrimeWindows.Returns
