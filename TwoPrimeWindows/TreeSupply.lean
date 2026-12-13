module
public import TwoPrimeWindows.TreeLift

/-!
# Divisors for realizing the extra multipliers

The weights are products of the same ratios that occur in the
ordinary blocks. The unreduced multipliers fit above the previous cut.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Tree

open Finset
variable {s B R j u b v l n : ℕ}

def stock (s b j l : ℕ) :=
  2^l*(ratio s (b*2^j)*weight s (s^b) j)

def supply (s b : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => supply s b j * ratio s (b*2^j)

lemma weight_pos (s B j : ℕ) : 0 < weight s B j := by
  induction j with
  | zero => simp [weight]
  | succ j ih => rw [weight]; positivity

lemma stock_pos (s b j l : ℕ) : 0 < stock s b j l :=
  Nat.mul_pos (by positivity) (Nat.mul_pos (ratio_pos ..) (weight_pos ..))

theorem weight_eq (hs : 3 ≤ s) (b j : ℕ) :
    weight s (s^b) j = (s-1)^j*supply s b j := by
  induction j with
  | zero => simp [weight,supply]
  | succ j ih =>
    rw [weight,ih,← pow_mul,← ratio_id hs,supply,pow_succ]
    ring

theorem supply_identity (hs : 3 ≤ s) (b j l P : ℕ) :
    (2^(l+j+3)*(s*j*(s-1)^j)*P) * supply s b (j+1) =
      8*2^j*s*j*P*stock s b j l := by
  rw [stock,weight_eq hs,supply,pow_add,pow_add]
  ring

lemma node_divisor (hs : 3 ≤ s) (hb : 0 < B) (hr : 0 < R)
    (hu : u ∈ nodes s B R j) :
    0 < u ∧ u ≤ R*weight s B j ∧ u ∣ B^(2^j)*(R*weight s B j) := by
  induction j generalizing R with
  | zero =>
    simp only [nodes,mem_singleton] at hu
    subst u
    simp [weight,hr]
  | succ j ih =>
    let z := 1+(s-2)*B^(2^j)
    have hp := weight_pos s B (j+1)
    have hz : B^(2^j) ≤ z :=
      (Nat.le_mul_of_pos_left _ (by omega : 0 < s-2)).trans (Nat.le_add_left _ 1)
    rw [nodes,mem_insert,mem_union] at hu
    rcases hu with rfl|h|h
    · exact ⟨by positivity,le_rfl,dvd_mul_left _ _⟩
    · obtain ⟨ht,he,hd⟩ := ih hr h
      refine ⟨ht,he.trans ?_,hd.trans ?_⟩
      · rw [weight,← Nat.mul_assoc]
        exact Nat.le_mul_of_pos_right _ (by positivity)
      · refine ⟨B^(2^j)*z,?_⟩
        rw [weight,pow_succ (2:ℕ) j,pow_mul]
        unfold z
        ring
    · obtain ⟨ht,he,hd⟩ := ih (R:=R*B^(2^j)) (by positivity) h
      refine ⟨ht,he.trans ?_,hd.trans ?_⟩
      · rw [Nat.mul_right_comm R,weight,Nat.mul_assoc R (weight s B j)]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hz)
      · refine ⟨z,?_⟩
        rw [weight,pow_succ (2:ℕ) j,pow_mul]
        unfold z
        ring

theorem extra_divisor (hs : 3 ≤ s) (hv : v=b*2^j) (hn : n=s^v)
    (hu : u ∈ extra s b j l) :
    0 < u ∧ u ≤ stock s b j l ∧ u ∣ n*stock s b j l := by
  have hs' : 0 < s := by omega
  have he : n=(s^b)^(2^j) := by rw [hn,hv,pow_mul]
  unfold stock
  rcases mem_union.mp hu with h|h
  · obtain ⟨h₁,h₂,h₃⟩ := node_divisor hs (Nat.pow_pos hs') (ratio_pos ..) h
    refine ⟨h₁,h₂.trans (Nat.le_mul_of_pos_left _ (by positivity)),h₃.trans ?_⟩
    rw [he,Nat.mul_left_comm _ (2^l)]
    exact dvd_mul_left _ _
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have hr := ratio_pos s (b*2^j)
    have hw := weight_pos s (s^b) j
    have hi' := Nat.succ_le_of_lt (mem_range.mp hi)
    exact ⟨by positivity,Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) hi'),dvd_mul_of_dvd_right
      (mul_dvd_mul (pow_dvd_pow _ hi') (dvd_refl _)) _⟩

lemma weight_le (hs : 3 ≤ s) (hb : 0 < B) (j : ℕ) :
    B*weight s B j ≤ (s-1)^j*B^(2^j) := by
  induction j with
  | zero => simp [weight]
  | succ j ih =>
    have hh : 1+(s-2)*B^(2^j) ≤ (s-1)*B^(2^j) := by
      have hx : 1 ≤ B^(2^j) := Nat.pow_pos hb
      rw [show s-1=(s-2)+1 by omega,Nat.add_mul,one_mul]
      omega
    rw [weight,← Nat.mul_assoc]
    apply (Nat.mul_le_mul ih hh).trans
    rw [pow_succ (s-1),pow_succ (2:ℕ) j,pow_mul]
    apply le_of_eq
    ring

theorem stock_lt (hs : 3 ≤ s) (hb : 0 < b) (hl : 2^l < 2*s^b)
    (hv : v=b*2^j) (hn : n=s^v) : stock s b j l < n^3 := by
  have hs' : 0 < s := by omega
  have hr := ratio_pos s v
  have hw := weight_pos s (s^b) j
  have hn' : 0 < n := by rw [hn]; positivity
  have he : 2*(s-1)^j ≤ n := by
    rw [hn,hv]
    apply (Nat.mul_le_mul (show 2 ≤ s by omega)
      (Nat.pow_le_pow_left (Nat.sub_le s 1) j)).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hs'
      (j.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_left _ hb))
  have hR : ratio s v ≤ n := by
    rw [hn,← ratio_sum hs]
    exact Nat.le_add_left _ _
  have hz : s^b*weight s (s^b) j ≤ (s-1)^j*n := by
    rw [hn,hv,pow_mul]
    exact weight_le hs (Nat.pow_pos hs') _
  rw [stock,← hv]
  calc
    _ < 2*s^b*(ratio s v * weight s (s^b) j) :=
      Nat.mul_lt_mul_of_pos_right hl (by positivity)
    _ = 2*ratio s v * (s^b * weight s (s^b) j) := by ring
    _ ≤ 2*n*((s-1)^j*n) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hR) hz
    _ = 2*(s-1)^j*n^2 := by ring
    _ ≤ n*n^2 := Nat.mul_le_mul_right _ he
    _ = _ := by ring

end LocalTransfer.Dyadic.Profile.Tree
