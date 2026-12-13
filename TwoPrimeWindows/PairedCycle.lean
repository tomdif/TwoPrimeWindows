module
public import TwoPrimeWindows.PairedRun
public import TwoPrimeWindows.TreeStage

/-!
# A cycle with a fresh starting point

Cycle i runs 2^i blocks. Its opening list adds a factor i+1 to
the persistent common divisor and provides a short representative
without needing any information from previous cycles.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Paired

open _root_.LocalTransfer.Dyadic.Profile.Tree Finset

variable {s c i P T F t h : ℕ}

/-- A price coefficient depending only on the base. -/
def fee (s c : ℕ) := 2*Nat.clog 2 s*c+4*c+11

structure Cycle (s c i P T : ℕ) (A : Finset ℕ) : Prop
    extends Traced s i.factorial P T (fee s c*2^i) (fee s c*2^(2^i)) (2^i*4) A where
  near : 2^(Nat.clog 2 s*c+i)*(2*(i+1)) ≤ P → NearCuts P T A
  next : s^c*(i+1).factorial ∣ T
  growth : s^(2^(2^i)) ≤ T
  enter : ∀ x : Profile, clear x s A → ∃ a : ℤ, x.represents T a ∧ s*a.natAbs < T ∧
    ∀ z, x.represents P z → s*z.natAbs < P → z=a

lemma cycle_cost {n a : ℕ} (hn : i < n) (ha : a ≤ 4*c+9) :
    2*(Nat.clog 2 s*c+i)+2+n*a ≤ fee s c*n := by
  have hp : 0 < n := by omega
  have hh := Nat.le_mul_of_pos_right (2*Nat.clog 2 s*c) hp
  have hl := Nat.mul_le_mul_left n ha
  unfold fee
  linarith only [hh,hl,hn]

lemma prep_stock (hs : 3 ≤ s) (hg : s^c*i.factorial ∣ P) :
    stock s c c (i+1).factorial ∣ 2^(Nat.clog 2 s*c+i)*(2*(i+1))*P := by
  obtain ⟨r,hr⟩ := hg
  have he : c ≤ Nat.clog 2 s*c+i := (Nat.le_mul_of_pos_left _ (Nat.clog_pos (by decide) (show 1 < s by omega))).trans
    (Nat.le_add_right _ _)
  obtain ⟨m,hm⟩ := pow_dvd_pow (2:ℕ) he
  rw [hr,hm,Nat.factorial_succ]
  exact ⟨2*m*r,by unfold stock; ring⟩

theorem build_cycle (hs : 3 ≤ s) (hc : c=depth s) (hp : 0 < P)
    (hg : s^c*i.factorial ∣ P) : ∃ T A, Cycle s c i P T A := by
  let F := 2*(i+1)
  let h := Nat.clog 2 s*c+i
  let Q := 2^h*F*P
  have hs' : 0 < s := by omega
  have hh : 0 < c := by rw [hc]; exact Nat.zero_lt_of_lt (depth_ge_two s)
  have hf : 1 < F := by unfold F; omega
  obtain ⟨t,ht,ht'⟩ := bracket hf
  have hfit : t ≤ h := by
    have hF : F ≤ 2^(i+1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ i.lt_two_pow_self
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (ht.trans_le hF)
    unfold h
    omega
  have first : Traced s i.factorial P Q (2*h+2) (2*h+2) 0 (prep P F t h) :=
    ⟨preparation hs hp (dvd_trans (dvd_mul_left _ _) hg) hf hfit,
      prep_route hs hp hfit ht ht'⟩
  have hstock : stock s c c (i+1).factorial ∣ Q := prep_stock hs hg
  obtain ⟨T,A,r⟩ := build_run hs hc (by positivity : 0 < 2^i) first.pos hstock
  have he := first.append (r.toTraced.of_dvd (Nat.factorial_dvd_factorial
    (Nat.le_succ _))) hs'
  rw [Nat.zero_add] at he
  have hd : s^c*(i+1).factorial ∣ Q :=
    dvd_trans (mul_dvd_mul (dvd_mul_right _ _) (dvd_refl _)) hstock
  have hl : i < 2^(2^i) := i.lt_two_pow_self.trans (2^i).lt_two_pow_self
  refine ⟨_,_,⟨he.weaken hs' (cycle_cost i.lt_two_pow_self (by omega))
    (by rw [Nat.mul_comm (4*c+2)]; exact cycle_cost hl (by omega)),
    ?_,dvd_trans hd r.span,r.floor hh hs',?_⟩⟩
  · intro he'
    have hq : Q ≤ P^2 := by
      rw [sq]
      exact Nat.mul_le_mul_right P he'
    exact (near_of_end first.toSegment hq).append r.near first.toSegment r.toSegment
  intro x hx
  obtain ⟨a,ha,hshort,heq⟩ := preparation_start hs hp hf hfit ht' hx.left
  have hcap : s^c ≤ 2^h := by
    have ht₀ := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) s) c
    rw [← pow_mul] at ht₀
    exact ht₀.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
  have hinit : s^c*a.natAbs < Q := by
    calc
      _ ≤ 2^h*(s*a.natAbs) := Nat.mul_le_mul hcap (Nat.le_mul_of_pos_left _ hs')
      _ < 2^h*(F*P) := Nat.mul_lt_mul_of_pos_left hshort (by positivity)
      _ = Q := by unfold Q; ring
  have hfinal := (r.carry x a hx.right ha hinit).1
  have hle : s ≤ s^c := by simpa using Nat.pow_le_pow_right hs' hh
  exact ⟨a,hfinal,(Nat.mul_le_mul_right _ hle).trans_lt (hinit.trans r.lt),heq⟩

end LocalTransfer.Dyadic.Profile.Paired
