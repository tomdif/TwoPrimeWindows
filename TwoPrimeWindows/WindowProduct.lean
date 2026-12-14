module
public import TwoPrimeWindows.WindowPeriod
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.Ring.Int

/-!
# Averaging one window at a time

When i has no outgoing edge, a single time shift fixes the other
windows and carries residue zero at i to the opposite endpoint.
This gives the exact product rule by induction.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Windows

open Finset
open scoped Classical

variable {ι : Type*} {S T : Finset ι} {q d : ι → ℕ} {P : ℕ} {i j : ι}

private lemma combine {r a b c : ℕ} (hr : 0 < r) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (h₁ : r.gcd a ∣ c) (h₂ : r.gcd b ∣ c) :
    r.gcd (a.lcm b) ∣ c := by
  have hl := Nat.lcm_ne_zero ha.ne' hb.ne'
  rw [← Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_left _ hr).ne' hc.ne',
    Nat.factorization_gcd hr.ne' ha.ne'] at h₁
  rw [← Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_left _ hr).ne' hc.ne',
    Nat.factorization_gcd hr.ne' hb.ne'] at h₂
  rw [← Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_left _ hr).ne' hc.ne',
    Nat.factorization_gcd hr.ne' hl,Nat.factorization_lcm ha.ne' hb.ne']
  intro p
  have u := h₁ p
  have v := h₂ p
  simp only [Finsupp.inf_apply,Finsupp.sup_apply] at u v ⊢
  rw [inf_sup_left]
  exact sup_le u v

private lemma common {r c : ℕ} (hr : 0 < r) (hc : 0 < c)
    (h : ∀ j ∈ S, 0 < q j ∧ r.gcd (q j) ∣ c) :
    ∃ L : ℕ, 0 < L ∧ r.gcd L ∣ c ∧ ∀ j ∈ S, q j ∣ L := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert i T hi ih =>
    obtain ⟨hp,hg⟩ := h i (mem_insert_self ..)
    obtain ⟨L,hl,hd,ht⟩ := ih fun j hj => h _ (mem_insert_of_mem hj)
    refine ⟨Nat.lcm (q i) L,Nat.pos_of_ne_zero (Nat.lcm_ne_zero hp.ne' hl.ne'),
      combine hr hp hl hc hg hd,fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl|hj
    · exact Nat.dvd_lcm_left ..
    · exact (ht j hj).trans (Nat.dvd_lcm_right ..)

/-- One common rotation suffices for all the other tests. -/
theorem Sink.rotation (hs : Sink S q d i) (h : Valid S q d P) (hi : i ∈ S) :
    ∃ x, x ≡ d i [MOD q i] ∧ ∀ j ∈ S.erase i, q j ∣ x := by
  have he (j : ι) (hj : j ∈ S.erase i) :
      0 < q j ∧ Nat.gcd (q i) (q j) ∣ d i := by
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    exact ⟨h.period hj, of_not_not fun hn => hs j hj ⟨hne.symm,hn⟩⟩
  obtain ⟨L,_,hg,hl⟩ := common (h.period hi) (h.size i hi) he
  obtain ⟨x,hx,hy⟩ := Nat.chineseRemainder' (n:=q i) (m:=L) (Nat.modEq_zero_iff_dvd.mpr hg)
  exact ⟨x,hx,fun j hj => (hl j hj).trans (Nat.modEq_zero_iff_dvd.mp hy)⟩

private lemma cross {r c x : ℕ} (hc : c < r) (hx : x ≡ c [MOD r])
    (f : ℕ → ℤ) (hf : ∀ t, f (x+t) = f t)
    (hr : r ∣ P) (hp : ∀ t, f (P+t) = f t) (a : ℕ) :
    ∑ t ∈ range P, endpoint r c (t+a) * f t = 0 := by
  let g := fun t : ℕ => (if (t+a)%r = c then (1:ℤ) else 0) * f t
  have hg (t : ℕ) : g (P+t) = g t := by
    simp only [g,add_assoc,mod_add hr,hp]
  have he (t : ℕ) : (x+t+a)%r = c ↔ (t+a)%r = 0 := by
    rw [add_assoc]
    have ht : x + (t+a) ≡ c [MOD r] ↔ t+a ≡ 0 [MOD r] := by
      exact ⟨fun h => hx.add_left_cancel (by simpa using h),
        fun h => by simpa using hx.add h⟩
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt hc,Nat.zero_mod] using ht
  have h (t : ℕ) : endpoint r c (t+a) * f t = g (x+t) - g t := by
    simp only [g,endpoint,hf,he,sub_mul]
  simp_rw [h]
  rw [sum_sub_distrib,rotate g hg,sub_self]

private lemma average {r c x : ℕ} (hd : 0 < c) (hc : c < r) (hx : x ≡ c [MOD r])
    (f : ℕ → ℤ) (hf : ∀ t, f (x+t) = f t)
    (hr : r ∣ P) (hp : ∀ t, f (P+t) = f t) (a : ℕ) :
    (r:ℤ)*(∑ t ∈ range P, block r c (t+a) * f t) =
    (c:ℤ)*(∑ t ∈ range P, f t) := by
  let N := fun b : ℕ => ∑ t ∈ range P, block r c (t+b) * f t
  have hn (b : ℕ) : N b = N 0 := by
    induction b with
    | zero => rfl
    | succ b ih =>
      rw [← ih,← sub_eq_zero]
      unfold N
      simp only [← sum_sub_distrib,← sub_mul,← add_assoc,step hd hc]
      exact cross hc hx f hf hr hp b
  calc
    _ = ∑ _ ∈ range r, N a := by simp [N]
    _ = ∑ b ∈ range r, N b := sum_congr rfl fun b _ => (hn a).trans (hn b).symm
    _ = _ := by
      unfold N
      rw [sum_comm]
      simp only [← sum_mul,block_sum hc,mul_sum]

theorem Sink.average (hs : Sink S q d i) (h : Valid S q d P) (hi : i ∈ S)
    (a : ι → ℕ) :
    (q i:ℤ)*hits S q d P a = (d i:ℤ)*hits (S.erase i) q d P a := by
  obtain ⟨x,hx,hj⟩ := hs.rotation h hi
  let f := fun t : ℕ => ∏ j ∈ S.erase i, block (q j) (d j) (t+a j)
  have he (r : ℕ) (hd : ∀ j ∈ S.erase i, q j ∣ r) (t : ℕ) : f (r+t) = f t := by
    exact prod_congr rfl fun j hj => by simp only [block,add_assoc,mod_add (hd j hj)]
  unfold hits
  simp_rw [← mul_prod_erase _ _ hi]
  exact Windows.average (h.size i hi) (h.lt i hi) hx f (he x hj) (h.dvd i hi)
    (he P fun j h' => h.dvd j (mem_of_mem_erase h')) (a i)

/-- The exact product rule, with denominators cleared. -/
theorem Acyclic.product (ha : Acyclic S q d) (h : Valid S q d P) (a : ι → ℕ) :
    (∏ i ∈ S, (q i:ℤ))*hits S q d P a = P * ∏ i ∈ S, (d i:ℤ) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · simp [hits]
    obtain ⟨i,hi,hs⟩ := ha S (Subset.refl _) hne
    have ht := ih (S.erase i) (erase_ssubset hi)
      (ha.sub (erase_subset ..)) (h.sub (erase_subset ..))
    rw [← mul_prod_erase S (fun i => (q i:ℤ)) hi,
      ← mul_prod_erase S (fun i => (d i:ℤ)) hi,
      mul_comm (q i:ℤ),mul_assoc,hs.average h hi,
      mul_left_comm _ (d i:ℤ),ht]
    ring

theorem Acyclic.flat (ha : Acyclic S q d) (h : Valid S q d P) : Flat S q d P := by
  intro a b
  have hp : 0 < ∏ i ∈ S, (q i:ℤ) := by
    exact prod_pos fun i hi => Int.natCast_pos.mpr (h.period hi)
  exact mul_left_cancel₀ hp.ne' ((ha.product h a).trans (ha.product h b).symm)

end LocalTransfer.Dyadic.Profile.Windows
