module
public import TwoPrimeWindows.TreePrepare
public import TwoPrimeWindows.TreeFinish

/-!
# One complete stage

The index j starts at one. The input common divisor G is multiplied
by j for the next stage. Both the initial and continuing statements
are included in enter, so a finite exceptional prefix is harmless.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Tree

open Finset
variable {s j b F l t P T n v G : ℕ} {A : Finset ℕ}

structure Stage (s j G P T : ℕ) (A : Finset ℕ) : Prop
    extends Traced s G P T (32*s*2^j) (32*s*(2^j)^3) (0+(j+1)+(6+2^j)) A where
  next : s^(8*(2^j*2^j))*(G*j) ∣ T
  growth : s^((2^j)^3) ≤ T
  enter : ∀ x : Profile, clear x s A → ∃ a : ℤ, x.represents T a ∧
    s*a.natAbs < T ∧ ∀ z : ℤ, x.represents P z → s*z.natAbs < P → z = a

lemma bracket (hf : 1 < F) : ∃ t : ℕ, 2^t < F ∧ F ≤ 2^(t+1) := by
  have h : ∃ i : ℕ, F ≤ 2^i := ⟨F,F.lt_two_pow_self.le⟩
  let i := Nat.find h
  have h₁ : F ≤ 2^i := Nat.find_spec h
  have hi : 0 < i := Nat.pos_of_ne_zero (by intro he; rw [he,pow_zero] at h₁; omega)
  exact ⟨i-1,lt_of_not_ge (Nat.find_min h (show i-1 < i by omega)),
    by rw [Nat.sub_add_cancel hi]; exact h₁⟩

lemma parameters (hs : 3 ≤ s) (hj : 0 < j) (hb : b=2^j) (hf : F=s*j*(s-1)^j) :
    1 < F ∧ ∃ l t : ℕ, s^b ≤ 2^l ∧ 2^l < 2*s^b ∧ l ≤ s*b ∧
    t ≤ l+j+3 ∧ 2^t < F ∧ F ≤ 2^(t+1) := by
  have hp : 0 < b := by rw [hb]; positivity
  have hsj : s ≤ s*j := Nat.le_mul_of_pos_right _ hj
  have hF : 1 < F := by
    rw [hf]
    exact (show 1 < s by omega).trans_le
      (hsj.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))))
  have hs' : 0 < s := by omega
  obtain ⟨l,hl,hL⟩ := bracket (one_lt_pow₀ (show 1 < s by omega) hp.ne')
  obtain ⟨t,ht,hT⟩ := bracket hF
  have hsb : s^b ≤ 2^(s*b) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left s.lt_two_pow_self.le _
  have he : j+1 ≤ b := by rw [hb]; exact j.lt_two_pow_self
  have hF' : F ≤ 2^(l+1+j) := by
    rw [hf]
    calc
      _ ≤ s*j*s^j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = s^(j+1)*j := by rw [pow_succ]; ring
      _ ≤ 2^(l+1)*2^j :=
        Nat.mul_le_mul ((Nat.pow_le_pow_right hs' he).trans hL) j.lt_two_pow_self.le
      _ = _ := (pow_add ..).symm
  have hl' : l < s*b := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (hl.trans_le hsb)
  have ht' : t < l+1+j := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (ht.trans_le hF')
  exact ⟨hF,l+1,t,hL,by rw [pow_succ']; omega,hl',by omega,ht,hT⟩

lemma stage_price (hs : 3 ≤ s) (hb : b=2^j) (hl : l ≤ s*b) :
    (2*(l+j+3)+2+(j+1))+(6*(2*2^j+l)+b) ≤ 32*s*2^j := by
  have hj : j < b := hb.symm ▸ j.lt_two_pow_self
  have hsb := Nat.mul_le_mul_right b hs
  rw [← hb, Nat.mul_assoc]
  omega

lemma stage_length (hs : 3 ≤ s) (hb : b=2^j) (hl : l ≤ s*b) :
    2*(l+j+3)+2+2*(b*2^j)+(6*(3*(b*2^j)+1)+b*(2*(b*2^j)+1))
      ≤ 32*s*(2^j)^3 := by
  have hj : j < b := hb.symm ▸ j.lt_two_pow_self
  have hp : 0 < b := by omega
  have h₁ : b ≤ b^3 := by simpa using Nat.pow_le_pow_right hp (by decide : 1 ≤ 3)
  have h₂ : b*b ≤ b^3 := by simpa [sq] using Nat.pow_le_pow_right hp (by decide : 2 ≤ 3)
  have h₃ := Nat.mul_le_mul_left s h₁
  have h₄ := Nat.mul_le_mul_right (b^3) hs
  rw [← hb,show b*(2*(b*b)+1)=2*b^3+b by ring,Nat.mul_assoc 32]
  omega

theorem make_stage (hs : 3 ≤ s) (hj : 0 < j) (hp : 0 < P)
    (hg : s^(2*(2^j*2^j))*G ∣ P) : ∃ T A, Stage s j G P T A := by
  let b := 2^j
  let v := b*2^j
  let n := s^v
  let F := s*j*(s-1)^j
  obtain ⟨hF,l,t,hl,hl',hls,ht,ht₀,ht'⟩ := parameters hs hj (show b=2^j from rfl)
    (show F=s*j*(s-1)^j from rfl)
  let H := l+j+3
  let A := 2^H*F*P
  have hs' : 0 < s := by omega
  have hb : 0 < b := by unfold b; positivity
  have hh : n^2*G ∣ P := by
    change (s^v)^2*G ∣ P
    rw [← pow_mul,Nat.mul_comm v]
    exact hg
  have he : Traced s G P A (2*H+2) (2*H+2) 0 (prep P F t H) :=
    ⟨preparation hs hp (dvd_trans (dvd_mul_left _ _) hh) hF ht,
      prep_route hs hp ht ht₀ ht'⟩
  have hsmall : s^v*G ∣ A := by
    exact dvd_mul_of_dvd_right (dvd_trans
      (mul_dvd_mul (dvd_pow_self n (by decide : (2:ℕ) ≠ 0)) (dvd_refl G)) hh) _
  obtain ⟨C,hC,hc⟩ := supply_blocks hs hb he.pos hsmall
  let L := A*supply s b (j+1)
  let W := stock s b j l
  have hstock : n^2*W*(G*j) ∣ L := by
    have heq : L = 8*2^j*s*j*P*W := supply_identity hs b j l P
    obtain ⟨m,hm⟩ := hh
    rw [heq,hm]
    refine ⟨8*2^j*s*m,?_⟩
    ring
  obtain ⟨T,B,hB,hd,hg',hc'⟩ :=
    finish_stage hs hb hl hl' (show v=b*2^j from rfl) rfl (show n=s^v from rfl)
      hC.pos hstock
  have hpack := (he.append hC hs').append (hB.of_dvd (dvd_mul_right _ _)) hs'
  refine ⟨T,_,⟨hpack.weaken hs' (stage_price hs rfl hls) (stage_length hs rfl hls),?_,hg',?_⟩⟩
  · change s^(8*v)*(G*j) ∣ T
    rw [Nat.mul_comm 8 v,pow_mul]
    exact hd
  intro x hx
  obtain ⟨a,ha,hbound,heq⟩ := preparation_start hs hp hF ht ht' hx.left.left
  have hinit : 2^(j+1)*s^b*(s*a.natAbs) < A := by
    calc
      _ ≤ 2^(j+1)*2^l*(s*a.natAbs) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl)
      _ = 2^(j+1+l)*(s*a.natAbs) := by rw [← pow_add]
      _ ≤ 2^H*(s*a.natAbs) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by unfold H; omega))
      _ < 2^H*(F*P) := Nat.mul_lt_mul_of_pos_left hbound (by positivity)
      _ = A := (Nat.mul_assoc ..).symm
  have hw : a.natAbs ≤ s*a.natAbs := Nat.le_mul_of_pos_left _ hs'
  obtain ⟨hz,hz'⟩ := hc x a (s*a.natAbs) hx.left.right ha hw hinit
  have hlast : s^(2*v+1)*a.natAbs < L := by
    rw [pow_succ,Nat.mul_assoc]
    exact hz'
  have hLT : L < T := hB.lt
  have hmul := Nat.pow_le_pow_right hs' (show 1 ≤ 2*v+1 by omega)
  rw [pow_one] at hmul
  exact ⟨a,hc' _ _ hx.right hz hlast,(Nat.mul_le_mul_right _ hmul).trans_lt
    (hlast.trans hLT),heq⟩

end LocalTransfer.Dyadic.Profile.Tree
