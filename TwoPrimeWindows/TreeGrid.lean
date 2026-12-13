module
public import TwoPrimeWindows.RadixBlock

/-!
# The finite grid and the extreme digits

A hit on this grid uses the left endpoint and excludes the right one.
This is the condition stable under a small positive perturbation when
the actual test is required to miss strictly.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Tree

def phase (n k u : ℕ) : ℕ := u*k % n

def Detects (s n k u : ℕ) : Prop :=
  n ≤ s * phase n k u ∧ s * phase n k u < (s-1)*n

variable {s n k u R v i : ℕ}

lemma phase_mul (w n k u : ℕ) :
    phase n k (w*u) = (w*phase n k u) % n := by
  simp only [phase,Nat.mul_assoc,Nat.mul_mod_mod]

lemma phase_add (n k u w : ℕ) :
    phase n k (u+w) = (phase n k u + phase n k w) % n := by
  simp only [phase,Nat.add_mul]
  exact Nat.add_mod _ _ _

lemma phase_lt (hn : 0 < n) (k u : ℕ) : phase n k u < n := Nat.mod_lt _ hn

lemma unhit (h : ¬Detects s n k u) (hu : s*phase n k u < (s-1)*n) :
    s*phase n k u < n :=
  lt_of_not_ge fun hl => h ⟨hl,hu⟩

lemma digit_step (hs : 3 ≤ s) (hn : 0 < n) (h : ¬Detects s n k u)
    (hd : s-1 ∣ phase n k (s*u)) : s-1 ∣ phase n k u := by
  let x := phase n k u
  have hx : x < n := phase_lt hn _ _
  rw [phase_mul] at hd
  have hsx : s-1 ∣ s*x := by
    by_cases hlt : s*x < n
    · exact (Nat.mod_eq_of_lt hlt) ▸ (show s-1 ∣ s*x%n from hd)
    have hge : (s-1)*n ≤ s*x := le_of_not_gt (fun he =>
      h ⟨le_of_not_gt hlt,he⟩)
    have hhi : s*x < (s-1+1)*n := by
      rw [Nat.sub_add_cancel (by omega)]
      exact Nat.mul_lt_mul_of_pos_left hx (by omega)
    have hv : s*x/n = s-1 := Nat.div_eq_of_lt_le hge hhi
    have hz := Nat.mod_add_div (s*x) n
    rw [hv] at hz
    exact hz ▸ dvd_add (show s-1 ∣ s*x%n from hd) (dvd_mul_left _ _)
  have hy : s*x-(s-1)*x=x := by
    rw [← Nat.sub_mul,Nat.sub_sub_self (by omega),one_mul]
  exact (show s-1 ∣ x by simpa only [hy] using Nat.dvd_sub hsx (dvd_mul_right (s-1) x))

/-- Reading the chain backwards, every undetected suffix is divisible by s-1. -/
theorem suffix_dvd (hs : 3 ≤ s) (n_eq : n=s^v)
    (h : ∀ j < v, ¬Detects s n k (s^j)) (hi : i ≤ v) :
    s-1 ∣ phase n k (s^i) := by
  have hs' : 0 < s := by omega
  have hn : 0 < n := by rw [n_eq]; positivity
  induction hi using Nat.decreasingInduction with
  | self =>
    unfold phase
    rw [← n_eq,Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _)]
    exact dvd_zero _
  | of_succ i hi ih =>
    exact digit_step hs hn (h i hi) (by rwa [← pow_succ'])

/-- The inverse of s-1 on this grid gives an ordinary integer quotient. -/
lemma divide_phase (hs : 3 ≤ s) (hn : 0 < n)
    (hR : (s-1)*R = 1+(s-2)*n) (hd : s-1 ∣ phase n k u) :
    (s-1)*phase n k (R*u) = phase n k u := by
  have hp := phase_lt hn k u
  obtain ⟨d,hd⟩ := hd
  have hd' : d < n := (Nat.le_mul_of_pos_left d (by omega : 0 < s-1)).trans_lt
    (hd ▸ hp : (s-1)*d < n)
  rw [phase_mul,hd,← Nat.mul_assoc,Nat.mul_comm R,hR,add_mul,one_mul,Nat.mul_assoc,
    Nat.mul_left_comm (s-2) n,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hd']

lemma leaf_bound (hs : 3 ≤ s) (hn : 0 < n)
    (hR : (s-1)*R = 1+(s-2)*n) (hd : s-1 ∣ phase n k u) :
    s*phase n k (R*u) < (s-1)*n := by
  have he := divide_phase hs hn hR hd
  have hx := phase_lt hn k u
  have hy := phase_lt hn k (R*u)
  have hz := Nat.mul_le_mul_right n (show 2 ≤ s-1 by omega)
  rw [Nat.sub_mul,one_mul] at he
  omega

end LocalTransfer.Dyadic.Profile.Tree
