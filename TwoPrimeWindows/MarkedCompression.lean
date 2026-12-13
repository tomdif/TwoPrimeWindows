module
public import TwoPrimeWindows.MarkedDigits

/-!
# Compressing a phase by a radix block

If a previous test list forces the phase multiplied by R to have a
small signed representative, d additional power probes force that
representative to be divisible by R. Use R = 1 + 1 + s + ... + s^(d−1).
-/
@[expose] public section
namespace TwoPrimeWindows.Marked

open Finset TwoPrimeWindows.Returns LocalTransfer.Dyadic.Profile.Tree
noncomputable section
variable {s v i j p k n u d H t : ℕ} {M U A : Finset ℕ}

open LocalTransfer.Dyadic.Profile
variable {m L R : ℕ}

/-- An error strictly smaller than one over s^L, on a grid of order n. -/
def Tiny (s n L k : ℕ) :=
  ∃ a : ℤ, (n:ℤ) ∣ (k:ℤ)-a ∧ (s:ℤ)^L * |a| < n

def Slim (s n L : ℕ) (U : Finset ℕ) :=
  ∀ k, (∀ u ∈ U, ¬Detects s n k u) → Tiny s n L k

lemma signed_mod (k n : ℕ) : (n:ℤ) ∣ (k:ℤ)-↑(k%n) := by
  refine ⟨↑(k/n),?_⟩
  have h : (↑(k%n):ℤ)+n*↑(k/n) = k := by exact_mod_cast Nat.mod_add_div k n
  omega

lemma Tiny.mono (h : Tiny s n L k) (hs : 0 < s) (hm : m ≤ L) : Tiny s n m k := by
  obtain ⟨a,ha,hb⟩ := h
  exact ⟨a,ha,(mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by omega : (1:ℤ) ≤ s) hm) (abs_nonneg _)).trans_lt hb⟩

lemma Tiny.low (h : s^L*(k%n) < n) : Tiny s n L k := by
  refine ⟨↑(k%n),signed_mod k n,?_⟩
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast h

lemma Tiny.high (hr : k%n ≤ n) (h : s^L*(n-k%n) < n) : Tiny s n L k := by
  refine ⟨↑(k%n)-(n:ℤ),?_,?_⟩
  · rw [← sub_add]
    exact dvd_add (signed_mod k n) dvd_rfl
  rw [abs_of_nonpos (by omega),neg_sub,← Nat.cast_sub hr]
  exact_mod_cast h

lemma Tiny.dichotomy (h : Tiny s n L k) (hn : 0 < n) :
    s^L*(k%n) < n ∨ s^L*(n-k%n) < n := by
  obtain ⟨a,ha,hb⟩ := h
  obtain ⟨z,hz⟩ := dvd_sub ha (signed_mod k n)
  have ht := Nat.mod_lt k hn
  rcases le_or_gt z 0 with hl|hl
  · have hy := mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ) ≤ n by omega) hl
    have hw : (↑(k%n):ℤ) ≤ |a| := by have := le_abs_self a; omega
    left
    exact_mod_cast (mul_le_mul_of_nonneg_left hw
      (by positivity : (0:ℤ) ≤ (s:ℤ)^L)).trans_lt hb
  · have hy := le_mul_of_one_le_right (show (0:ℤ) ≤ n by omega) (by omega : 1 ≤ z)
    have hw : (↑(n-k%n:ℕ):ℤ) ≤ |a| := by
      rw [Nat.cast_sub ht.le]
      have := neg_le_abs a
      omega
    right
    exact_mod_cast (mul_le_mul_of_nonneg_left hw
      (by positivity : (0:ℤ) ≤ (s:ℤ)^L)).trans_lt hb

lemma center (hs : 3 ≤ s) (hn : 0 < n) (h : ¬Detects s n k u) :
    ∃ z : ℤ, -(n:ℤ) ≤ (s:ℤ)*((u:ℤ)*(k%n:ℕ)-z*n) ∧
      (s:ℤ)*((u:ℤ)*(k%n:ℕ)-z*n) ≤ n := by
  let z := u*(k%n)/n
  have he : (↑(phase n k u):ℤ) + n*↑z = u*↑(k%n:ℕ) := by
    have he' := Nat.mod_add_div (u*(k%n)) n
    rw [Nat.mul_mod_mod] at he'
    exact_mod_cast he'
  have hw : (u:ℤ)*(k%n:ℕ)-↑z*n = ↑(phase n k u) := by linarith only [he]
  have hlt : (s:ℤ)*↑(phase n k u) < (s:ℤ)*n := by
    exact_mod_cast Nat.mul_lt_mul_of_pos_left (phase_lt hn k u) (show 0<s by omega)
  rcases lt_or_ge (s*phase n k u) n with hh|hh
  · refine ⟨↑z,?_⟩
    rw [hw]
    have hl : (s:ℤ)*↑(phase n k u) < n := by exact_mod_cast hh
    exact ⟨(by omega : -(n:ℤ) ≤ 0).trans (by positivity),hl.le⟩
  have hh' : (s-1)*n ≤ s*phase n k u := not_lt.mp (fun ht => h ⟨hh,ht⟩)
  have hy : (↑(s-1:ℕ):ℤ)*n ≤ (s:ℤ)*↑(phase n k u) := by exact_mod_cast hh'
  rw [Nat.cast_sub (by omega),Nat.cast_one] at hy
  refine ⟨↑z+1,?_⟩
  rw [add_mul,one_mul,← sub_sub,hw,mul_sub]
  constructor <;> linarith only [hlt,hy,show (0:ℤ) ≤ n by omega]

lemma radix_test (hs : 3 ≤ s) (hn : 0 < n)
    (ht : ∀ i < d, ¬Detects s n k (s^i)) (R : ℕ) :
    Radix.test s (R*n) d (↑(R*(k%n):ℕ)) := by
  intro i hi
  obtain ⟨z,hl,hu⟩ := center hs hn (ht i hi)
  rw [Nat.cast_pow] at hl hu
  refine ⟨z,?_⟩
  rw [Nat.cast_mul,Nat.cast_mul]
  have hp : (0:ℤ) ≤ R := by omega
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hl hp,mul_le_mul_of_nonneg_left hu hp]

lemma radix_lower (s d : ℕ) : s^d ≤ Radix.sum s (d+1)+1 := by
  rw [Radix.sum]
  omega

/-- One lifting step. From accuracy m and d+1 tests obtain m+d
digits of accuracy. -/
lemma compress (hs : 3 ≤ s) (hn : 0 < n) (hd : d+1 ≤ m)
    (hR : R = Radix.sum s (d+1)+1) (h : Tiny s n m (R*(k%n)))
    (ht : ∀ i < d+1, ¬Detects s n k (s^i)) :
    Tiny s n (m+d) k := by
  have hr : 0 < R := by omega
  have hk := Nat.mod_lt k hn
  have hb : (↑(R*(k%n):ℕ):ℤ) ≤ (↑(R*n:ℕ):ℤ) := by exact_mod_cast Nat.mul_le_mul_left R hk.le
  obtain ⟨a,ha,hw⟩ := h
  have hh : |(s:ℤ)^(d+1)*a| < n := by
    rw [abs_mul,abs_of_nonneg (show (0:ℤ) ≤ (s:ℤ)^(d+1) by positivity)]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by omega : (1:ℤ) ≤ s) hd) (abs_nonneg _)).trans_lt hw
  obtain ⟨z,hz⟩ := Radix.unique_residue hs hn hR rfl (radix_test hs hn ht R)
    (by positivity) hb (abs_lt.mp hh).1 (abs_lt.mp hh).2 ha
  rw [Nat.cast_mul,Nat.cast_mul] at hz
  have he : a = (R:ℤ)*(↑(k%n)-(n:ℤ)*z) := by linarith only [hz]
  refine ⟨↑(k%n)-(n:ℤ)*z,?_,?_⟩
  · rw [← sub_add]
    exact dvd_add (signed_mod k n) (dvd_mul_right _ _)
  rw [he,abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ R),← mul_assoc] at hw
  rw [pow_add]
  have hle : (s:ℤ)^d ≤ R := by rw [hR]; exact_mod_cast radix_lower s d
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle
    (by positivity)) (abs_nonneg _)).trans_lt hw

lemma phase_move (n k u R : ℕ) :
    phase n (R*(k%n)) u = phase n k (R*u) := by
  rw [phase,phase,← mul_assoc,Nat.mul_mod_mod,mul_comm u R]

lemma Slim.step (hs : 3 ≤ s) (hn : 0 < n)
    (h : Slim s n m U) (hd : d+1 ≤ m) :
    ∃ V : Finset ℕ, V.card ≤ U.card + (d+1) ∧ Slim s n (m+d) V := by
  let R := Radix.sum s (d+1)+1
  let W := U.image (fun u => R*u)
  let P := (range (d+1)).image (fun i => s^i)
  refine ⟨W ∪ P,(card_union_le ..).trans (Nat.add_le_add card_image_le
    (card_image_le.trans (card_range _).le)),?_⟩
  intro k hmiss
  apply compress hs hn hd (show R = _ from rfl)
  · apply h
    intro u hu
    rw [Detects,phase_move]
    exact hmiss _ (mem_union_left _ (mem_image.mpr ⟨u,hu,rfl⟩))
  intro i hi
  exact hmiss _ (mem_union_right _ (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩))

end
end TwoPrimeWindows.Marked
