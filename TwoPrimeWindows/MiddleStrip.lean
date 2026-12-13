module
public import TwoPrimeWindows.MiddleChains

/-!
# The finite strip of Two Primes and the Middle Third, pp. 1–2
For B = 2*p the condition can be read directly as 3 * 2^L > B.
No assumption that p is prime is needed here.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile

variable {x : Profile} {m n : ℕ} {a b : ℤ}

def strip (x : Profile) (B L : ℕ) : Prop :=
  x.avoids (fun j => B^j) (fun _ => L)

def common (x : Profile) (B : ℕ) (a : ℤ) : Prop :=
  ∀ j : ℕ, x.represents (B^j) a

variable {B L : ℕ}

lemma strip_clear (hb : 2 ∣ B) :
    clears (fun j => B^j) (fun _ => L) := by
  intro j h _ ht
  have ht' : 3 ∣ B := by
    rcases Nat.prime_three.dvd_mul.mp ht with d|d
    · have := Nat.prime_three.dvd_of_dvd_pow d
      omega
    · exact Nat.prime_three.dvd_of_dvd_pow d
  refine ⟨1+h+j,fun k hk => ?_⟩
  have d := mul_dvd_mul ht' (mul_dvd_mul (pow_dvd_pow_of_dvd hb h) (dvd_refl (B^j)))
  apply dvd_trans d
  rw [← pow_add, ← pow_succ']
  exact pow_dvd_pow _ (by omega)

lemma strip_end (hb : 2 ∣ B) (hp : 0 < B) (ha : x.common B a) (i j : ℕ) :
    x.represents (2^i*B^j) a := by
  apply (ha (i+j)).down (by positivity) (by positivity)
  rw [pow_add]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd hb _) (dvd_refl _)

theorem strip_iff (hb : 2 ∣ B) (hp : 0 < B) (hw : B < 3*2^L) :
    x.strip B L ↔ ∃! a : ℤ, x.common B a := by
  have h2 := Nat.le_of_dvd hp hb
  constructor
  · intro hv
    have hd (j : ℕ) :
        last (fun j => B^j) (fun _ => L) j ∣ last (fun j => B^j) (fun _ => L) (j+1) :=
      mul_dvd_mul (dvd_refl _) (pow_dvd_pow _ (by omega))
    have hw' (j : ℕ) : B^j + B^(j+1) ≤ 3*last (fun j => B^j) (fun _ => L) j := by
      unfold last
      calc
        B^j+B^(j+1) = (B+1)*B^j := by ring
        _ ≤ (3*2^L)*B^j := Nat.mul_le_mul_right _ hw
        _ = 3*(2^L*B^j) := by ring
    obtain ⟨a,ha⟩ := avoids.stable hv (fun _ => by positivity) (strip_clear hb) hd hw'
    have h : x.common B a :=
      fun j => (ha j).down (by positivity) (by unfold last; positivity) (dvd_mul_left _ _)
    have d {z} (hz : x.common B z) (i : ℕ) : x.represents (2^i) z :=
      (hz i).down (by positivity) (by positivity) (pow_dvd_pow_of_dvd hb i)
    exact ⟨a,h,fun _ hk => agree_dyadic (d hk) (d h)⟩
  · rintro ⟨a,ha,_⟩
    refine ⟨3*a.natAbs, fun j hj i _ => ⟨a, strip_end hb hp ha i j,?_⟩⟩
    exact hj.trans ((j.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h2 j)).trans
      (Nat.le_mul_of_pos_left _ (by positivity)))

theorem strip_escape (hb : 2 ∣ B) (hp : 0 < B) (hw : B < 3*2^L)
    (hbad : ¬∃ a : ℤ, x.common B a) :
    ∀ J, ∃ j ≥ J, ∃ i ≤ L, ∀ a : ℤ, x.represents (2^i*B^j) a → 2^i*B^j < 3*a.natAbs := by
  have hh : ¬x.strip B L := fun h => hbad ((strip_iff hb hp hw).mp h).exists
  unfold strip avoids outside at hh
  push Not at hh
  exact hh

end LocalTransfer.Dyadic.Profile
