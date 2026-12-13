module
public import TwoPrimeWindows.TreePath

/-!
# Repeated blocks and the supply of divisors

The composition laws keep the same common divisor in all new tests.
The price is an upper bound on the surplus at every cutoff.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Tree

open Finset
variable {s F G H P T V c d b j : ℕ} {A B : Finset ℕ} {x : Profile} {a : ℤ}

structure Packed (s F P T c : ℕ) (A : Finset ℕ) : Prop extends Segment F P T A where
  price : Budget s P T c A

lemma Packed.append (h : Packed s F P T c A) (h' : Packed s F T V d B)
    (hs : 0 < s) : Packed s F P V (c+d) (A ∪ B) :=
  ⟨h.toSegment.append h'.toSegment, h.price.append h'.price hs h'.toSegment⟩

lemma Packed.weaken (h : Packed s F P T c A) (hs : 0 < s) (he : c ≤ d) :
    Packed s F P T d A := ⟨h.toSegment,h.price.weaken hs he⟩

lemma Packed.of_dvd (h : Packed s F P T c A) (he : G ∣ F) :
    Packed s G P T c A := ⟨h.toSegment.of_dvd he,h.price⟩

/-- A segment with a price bound and a selected increasing sequence
of length at most n, gaining k factors of s/(s-1). -/
structure Traced (s F P T c n k : ℕ) (A : Finset ℕ) : Prop extends Packed s F P T c A where
  route : Route s P T n k A

variable {n k l e : ℕ}

lemma Traced.append (h : Traced s F P T c n k A) (h' : Traced s F T V d l e B)
    (hs : 0 < s) : Traced s F P V (c+d) (n+l) (k+e) (A ∪ B) :=
  ⟨h.toPacked.append h'.toPacked hs,h.route.append h'.route⟩

lemma Traced.weaken (h : Traced s F P T c n k A) (hs : 0 < s) (he : c ≤ d) (hl : n ≤ l) :
    Traced s F P T d l k A := ⟨h.toPacked.weaken hs he,h.route.weaken hl⟩

lemma Traced.of_dvd (h : Traced s F P T c n k A) (he : G ∣ F) :
    Traced s G P T c n k A := ⟨h.toPacked.of_dvd he,h.route⟩

lemma clear.left (h : clear x s (A ∪ B)) : clear x s A :=
  fun q hq => h q (mem_union_left _ hq)

lemma clear.right (h : clear x s (A ∪ B)) : clear x s B :=
  fun q hq => h q (mem_union_right _ hq)

def Carries (s P T H : ℕ) (A : Finset ℕ) :=
  ∀ (x : Profile) (a : ℤ), clear x s A → x.represents P a →
    H*a.natAbs < P → x.represents T a

lemma Carries.append (h : Carries s P T H A) (h' : Carries s T V H B)
    (he : P ≤ T) : Carries s P V H (A ∪ B) := by
  intro x a hx hp ha
  exact h' x a hx.right (h x a hx.left hp ha) (ha.trans_le he)

theorem repeat_blocks (hs : 0 < s)
    (single : ∀ U : ℕ, 0 < U → G ∣ U →
      ∃ A, Traced s F U (V*U) c n 1 A ∧ Carries s U (V*U) H A)
    (hp : 0 < P) (hg : G ∣ P) (d : ℕ) (hd : 0 < d) :
    ∃ A, Traced s F P (V^d*P) (d*c) (d*n) d A ∧ Carries s P (V^d*P) H A := by
  induction d,hd using Nat.le_induction with
  | base => simpa using single P hp hg
  | succ i _ ih =>
    obtain ⟨A,ha,hA⟩ := ih
    obtain ⟨B,hb,hB⟩ := single _ ha.pos (dvd_mul_of_dvd_right hg _)
    rw [pow_succ',Nat.mul_assoc V, Nat.succ_mul, Nat.succ_mul]
    exact ⟨A ∪ B,ha.append hb hs,hA.append hB ha.lt.le⟩

theorem ordinary_packed (hs : 3 ≤ s) (hd : 0 < d) (hp : 0 < P)
    (hf : s^d*F ∣ P) :
    ∃ A, Traced s F P (ratio s d*P) 1 d 1 A ∧ Carries s P (ratio s d*P) (s^d) A := by
  cases d with
  | zero => omega
  | succ k =>
    have he : s^k*F ∣ P := dvd_trans
      (mul_dvd_mul (pow_dvd_pow s (Nat.le_succ k)) (dvd_refl _)) hf
    exact ⟨ordinaryBlock s k P,
      ⟨⟨ordinary_segment hs hp he,ordinary_budget hs hp he⟩,ordinary_route hs hp he⟩,
      fun _ _ hh hx ha => ordinary_carry hs hp he hx ha hh⟩

/-- Doubling the length of the next block is safe if one factor of two
is reserved for the loss R_d / s^d at the current block. -/
lemma double_length (hs : 3 ≤ s) {w : ℕ} (h : 2*s^d*w < P) :
    s^(2*d)*w < P*ratio s d := by
  have hp : 0 < P := Nat.zero_lt_of_lt h
  have hs' : 0 < s := by omega
  apply Nat.lt_of_mul_lt_mul_left (a:=2)
  calc
    _ = (2*s^d*w)*s^d := by rw [two_mul d,pow_add]; ring
    _ < P*s^d := Nat.mul_lt_mul_of_pos_right h (by positivity)
    _ < P*(2*ratio s d) := Nat.mul_lt_mul_of_pos_left (ratio_half hs d) hp
    _ = _ := by ring

/-- The exact sequence of ordinary blocks that creates the required stock. -/
theorem supply_blocks (hs : 3 ≤ s) (hb : 0 < b) (hp : 0 < P)
    (hf : s^(b*2^j)*F ∣ P) :
    ∃ A, Traced s F P (P*supply s b (j+1)) (j+1) (2*(b*2^j)) (j+1) A ∧
      ∀ (x : Profile) (a : ℤ) (w : ℕ), clear x s A → x.represents P a →
      a.natAbs ≤ w → 2^(j+1)*s^b*w < P →
      x.represents (P*supply s b (j+1)) a ∧
        s^(2*(b*2^j))*w < P*supply s b (j+1) := by
  have hs' : 0 < s := by omega
  induction j with
  | zero =>
    simp only [pow_zero,Nat.mul_one,zero_add,pow_one,supply,one_mul] at hf ⊢
    obtain ⟨A,hA,ha⟩ := ordinary_packed hs hb hp hf
    rw [Nat.mul_comm (ratio s b)] at hA ha
    refine ⟨A,hA.weaken hs' le_rfl (by omega),fun x a w hx he hw hlt => ?_⟩
    have h₁ : s^b*a.natAbs < P := by
      apply lt_of_le_of_lt _ hlt
      exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) hw
    exact ⟨ha _ _ hx he h₁,double_length hs hlt⟩
  | succ j ih =>
    have he : b*2^(j+1) = 2*(b*2^j) := by ring
    have hprev : s^(b*2^j)*F ∣ P :=
      dvd_trans (mul_dvd_mul (pow_dvd_pow s (by omega)) (dvd_refl _)) hf
    obtain ⟨A,hA,ha⟩ := ih hprev
    have hv : 0 < b*2^(j+1) := by positivity
    obtain ⟨B,hB,hh⟩ := ordinary_packed hs hv hA.pos
      (dvd_mul_of_dvd_left hf _)
    rw [supply,← Nat.mul_assoc P]
    rw [Nat.mul_comm (ratio s (b*2^(j+1)))] at hB hh
    refine ⟨A ∪ B,(hA.append hB hs').weaken hs' le_rfl (by omega),fun x a w hx hx' hw hlt => ?_⟩
    obtain ⟨hm,hn⟩ := ha x a (2*w) hx.left hx' (by omega) (by
      rw [show 2^(j+1)*s^b*(2*w) = 2^(j+1+1)*s^b*w by ring]
      exact hlt)
    rw [← he,← Nat.mul_assoc,Nat.mul_comm _ 2] at hn
    refine ⟨hh x a hx.right hm ?_,double_length hs hn⟩
    exact (Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) hw).trans_lt hn

end LocalTransfer.Dyadic.Profile.Tree
