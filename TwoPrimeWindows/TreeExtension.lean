module
public import TwoPrimeWindows.TreeBlocks

/-!
# A complete extension block

Both statements concern actual moduli in an interval, including the
integrality and divisibility conditions on the extra measurements.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Tree

open Finset
variable {F P s b j l v n : ℕ} {x : Profile} {a : ℤ}

def extList (s b j l : ℕ) :=
  chain s (3*(b*2^j)+1) ∪ extra s b j l

def extension (s b j l P : ℕ) :=
  let v := b*2^j
  readings (s^v*(ratio s (2*v+1)*P)) (extList s b j l)

theorem valid_extension (hs : 3 ≤ s) (hb : 0 < b) (hl : 2^l < 2*s^b)
    (hv : v=b*2^j) (hn : n=s^v) (hp : 0 < P)
    (hf : n^2*stock s b j l*F ∣ P) :
    usable F P (n*(ratio s (2*v+1)*P)) (extList s b j l) := by
  let R := ratio s (2*v+1)
  have hs' : 0 < s := by omega
  have hpos : 0 < n := hn.symm ▸ Nat.pow_pos hs'
  have hh : n^3 < n*R := by
    have hlt : n^2 < R := by
      rw [hn,← pow_mul,Nat.mul_comm v 2]
      exact (ratio_lt_le hs _).1
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_left hlt hpos
  intro u hu
  have hu' : 0 < u ∧ u ≤ n^3 ∧ u*F ∣ n*P := by
    rcases mem_union.mp hu with h|h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have hi' : i ≤ v*3 := by
        have := mem_range.mp hi
        omega
      have he : s^i ∣ n^3 := by rw [hn,← pow_mul]; exact pow_dvd_pow _ hi'
      have hle := Nat.le_of_dvd (by positivity) he
      refine ⟨by positivity,hle,dvd_trans (mul_dvd_mul he (dvd_refl F)) ?_⟩
      have h₁ : n^2*F ∣ P := dvd_trans
        (mul_dvd_mul (dvd_mul_right (n^2) _) (dvd_refl F)) hf
      rw [pow_succ',Nat.mul_assoc]
      exact mul_dvd_mul (dvd_refl _) h₁
    · obtain ⟨hu,h₁,h₂⟩ := extra_divisor hs hv hn h
      refine ⟨hu,h₁.trans (stock_lt hs hb hl hv hn).le,
        dvd_trans (mul_dvd_mul h₂ (dvd_refl F)) ?_⟩
      rw [Nat.mul_assoc]
      exact mul_dvd_mul (dvd_refl _) (dvd_trans
        (mul_dvd_mul (dvd_mul_left _ _) (dvd_refl _)) hf)
  refine ⟨hu'.1,?_,?_⟩
  · rw [Nat.mul_left_comm]
    exact dvd_mul_of_dvd_right hu'.2.2 _
  · rw [← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (hu'.2.1.trans_lt hh) hp

theorem extension_segment (hs : 3 ≤ s) (hb : 0 < b) (hl : 2^l < 2*s^b)
    (hv : v=b*2^j) (hn : n=s^v) (hp : 0 < P)
    (hf : n^2*stock s b j l*F ∣ P) :
    Segment F P (n*(ratio s (2*v+1)*P)) (extension s b j l P) := by
  unfold extension
  dsimp only
  rw [← hv,← hn]
  exact (valid_extension hs hb hl hv hn hp hf).segment hp
    (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) (mem_union_left _ (chain_one _ (by omega)))

/-- Strict avoidance on this block propagates the same signed integer and
adds v further powers of the base to the end. -/
theorem extension_carry (hs : 3 ≤ s) (hb : 0 < b)
    (hl : s^b ≤ 2^l) (hl' : 2^l < 2*s^b)
    (hv : v=b*2^j) (hn : n=s^v) (hp : 0 < P)
    (hf : n^2*stock s b j l*F ∣ P)
    (hx : x.represents P a) (ha : s^(2*v+1)*a.natAbs < P)
    (hh : clear x s (extension s b j l P)) :
    x.represents (n*(ratio s (2*v+1)*P)) a := by
  let D := ratio s (2*v+1)*P
  have hs' : 0 < s := by omega
  have hpos : 0 < n := hn.symm ▸ Nat.pow_pos hs'
  have hd : 0 < D := Nat.mul_pos (ratio_pos ..) hp
  have hu := valid_extension hs hb hl' hv hn hp hf
  unfold extension at hh
  dsimp only at hh
  rw [← hv,← hn] at hh
  have hxD : x.represents D a := by
    apply propagate hs hp rfl hx ha
    intro i hi
    have hm := chain_mem (s:=s) (show v+i < 3*(b*2^j)+1 by omega)
    obtain ⟨q,hq,he,_⟩ := hu.realize (mem_union_left _ hm)
    refine ⟨q,Nat.mul_left_cancel hpos ?_,(hh _ hq).outside⟩
    change n*D = s^(v+i)*q at he
    rw [pow_add,← hn,Nat.mul_assoc] at he
    exact he
  have hsize : s*n*a.natAbs < P := by
    rw [hn,← pow_succ']
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hs' (by omega))).trans_lt ha
  have hy : (D:ℤ) ∣ x.value (n*D) - a := by
    simpa using dvd_sub (x.agree hd (Nat.mul_pos hpos hd) (dvd_mul_left _ _)) hxD
  have htest := propagate_grid hs hl hv hn hy
    (fun i hi => hu.checks hp (mem_union_left _ (chain_mem (by omega))) hsize hh)
    (fun u h => hu.checks hp (mem_union_right _ h) hsize hh)
  unfold represents
  simpa [D] using dvd_neg.mpr htest

end LocalTransfer.Dyadic.Profile.Tree
