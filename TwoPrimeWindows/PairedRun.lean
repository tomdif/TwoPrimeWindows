module
public import TwoPrimeWindows.PairedBlock

/-!
# Doubling the length repeatedly

A run of n blocks has length parameter c times two to the n at
its end. Only n times a fixed bound is charged in the surplus.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Paired

open _root_.LocalTransfer.Dyadic.Profile.Tree Finset

variable {s c d n F P T Q : ℕ} {A : Finset ℕ}

structure Run (s c n F P T : ℕ) (A : Finset ℕ) : Prop
    extends Traced s F P T (n*(2*c+9)) ((4*c+2)*2^n) (n*4) A where
  near : NearCuts P T A
  next : stock s c (c*2^n) F ∣ T
  carry : ∀ (x : Profile) (a : ℤ), clear x s A → x.represents P a →
    s^c*a.natAbs < P → x.represents T a ∧ s^(c*2^n)*a.natAbs < T

lemma Block.again {a : ℕ} (h : Block s c d F P T A) (hs : 0 < s)
    (ha : s^d*a < P) : s^(2*d)*a < T := by
  rw [two_mul,pow_add,mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_left ha (Nat.pow_pos hs)).trans_le h.growth

lemma Run.floor (h : Run s c n F P T A) (hc : 0 < c) (hs : 0 < s) :
    s^(2^n) ≤ T := by
  have hd : s^(c*2^n) ∣ T :=
    dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) h.next
  exact (Nat.pow_le_pow_right hs (Nat.le_mul_of_pos_left _ hc)).trans (Nat.le_of_dvd h.pos hd)

lemma Run.append {R : Finset ℕ} (h : Run s c n F P T A) (hs : 0 < s)
    (g : Block s c (c*2^n) F T Q R) : Run s c (n+1) F P Q (A ∪ R) := by
  have he : c*2^(n+1)=2*(c*2^n) := by ring
  have hl : (4*c+2)*2^n+(4*(c*2^n)+2) ≤ (4*c+2)*2^(n+1) := by
    have hp : 0 < 2^n := by positivity
    rw [pow_succ]
    linarith
  have ht := h.toTraced.append g.toTraced hs
  rw [← Nat.succ_mul,← Nat.succ_mul] at ht
  refine ⟨ht.weaken hs le_rfl hl,h.near.append g.near h.toSegment g.toSegment,
    he.symm ▸ g.next,?_⟩
  intro x a hx ha hb
  obtain ⟨ht,hsmall⟩ := h.carry x a hx.left ha hb
  exact ⟨g.carry x a hx.right ht hsmall,by rw [he]; exact g.again hs hsmall⟩

theorem build_run (hs : 3 ≤ s) (hc : c=depth s) (hn : 0 < n)
    (hp : 0 < P) (hf : stock s c c F ∣ P) :
    ∃ T A, Run s c n F P T A := by
  have hbase : 0 < s := by omega
  subst c
  induction n,hn using Nat.le_induction with
  | base =>
    obtain ⟨V,W,u,p⟩ := choose_setup hs (le_refl (depth s))
    obtain ⟨R,g⟩ := p.block hp hf
    refine ⟨W*(s^depth s*u*(V*P)),R,⟨?_,g.near,?_,?_⟩⟩
    · rw [show Nat.succ 0=1 from rfl,one_mul,one_mul]
      exact g.toTraced.weaken hbase le_rfl (by rw [pow_one]; omega)
    · rw [pow_one,mul_comm (depth s) 2]
      exact g.next
    · intro x a hx ha hb
      rw [pow_one,mul_comm (depth s) 2]
      exact ⟨g.carry x a hx ha hb,g.again hbase hb⟩
  | succ n _ ih =>
    obtain ⟨T,A,h⟩ := ih
    obtain ⟨V,W,u,p⟩ := choose_setup hs
      (Nat.le_mul_of_pos_right (depth s) (by positivity : 0 < 2^n))
    obtain ⟨R,g⟩ := p.block h.pos h.next
    exact ⟨_,_,h.append hbase g⟩

end LocalTransfer.Dyadic.Profile.Paired
