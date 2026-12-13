module
public import TwoPrimeWindows.MiddleGlobal
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# A compatible residue system extending all eventual congruences

This compactness step only needs that each residue ring is finite.
The profile at unrelated moduli is left unspecified.
-/
@[expose] public section
open Filter
namespace LocalTransfer.Dyadic.Profile

/-- Residues of a sequence can be realized simultaneously, each infinitely often. -/
theorem residue_cluster (v : ℕ → ℤ) :
    ∃ x : Profile, ∀ (n : ℕ), 0 < n → ∀ K : ℕ, ∃ k ≥ K, x.represents n (v k) := by
  classical
  let f := Ultrafilter.of (atTop : Filter ℕ)
  have hv (n : ℕ) : ∃ b : ℤ, 0 < n → ∀ᶠ k in f, (n:ℤ) ∣ v k - b := by
    by_cases hp : 0 < n
    · let : NeZero n := ⟨hp.ne'⟩
      obtain ⟨b,hb⟩ := (Ultrafilter.eventually_exists_iff (f:=f)
        (P:=fun b : ZMod n => fun k => (v k : ZMod n) = b)).mp
        (Eventually.of_forall fun k => ⟨_,rfl⟩)
      refine ⟨(b.val:ℤ),fun _ => hb.mono fun k hk => ?_⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,hk]
      simp
    · exact ⟨0,fun h => False.elim (hp h)⟩
  choose w hw using hv
  have agree {m n : ℕ} (hm : 0<m) (hn : 0<n) (h : m ∣ n) :
      (m:ℤ) ∣ w n - w m := by
    obtain ⟨k,hk,hl⟩ := ((hw m hm).and (hw n hn)).exists
    simpa using dvd_sub hk (dvd_trans (show (m:ℤ) ∣ (n:ℤ) by exact_mod_cast h) hl)
  refine ⟨⟨w,agree⟩,?_⟩
  intro n hn K
  have h : ∀ᶠ k in f, K ≤ k := (eventually_ge_atTop K).filter_mono
    (Ultrafilter.of_le (atTop : Filter ℕ))
  obtain ⟨k,hk,hl⟩ := ((hw n hn).and h).exists
  exact ⟨k,hl,hk⟩

theorem residue_limit (v : ℕ → ℤ) :
    ∃ x : Profile, ∀ (n : ℕ), 0 < n → ∀ (a : ℤ),
      (∃ K, ∀ k ≥ K, (n:ℤ) ∣ v k - a) → x.represents n a := by
  obtain ⟨x,hx⟩ := residue_cluster v
  refine ⟨x,?_⟩
  rintro n hn a ⟨K,hK⟩
  obtain ⟨k,hl,hk⟩ := hx n hn K
  unfold represents at hk ⊢
  simpa using dvd_sub hk (hK k hl)

theorem residue_chain {q : ℕ → ℕ} (hp : ∀ i, 0 < q i)
    (hd : ∀ i, q i ∣ q (i+1)) {v : ℕ → ℤ}
    (hv : ∀ i, (q i:ℤ) ∣ v (i+1) - v i) :
    ∃ x : Profile, ∀ i, x.represents (q i) (v i) := by
  obtain ⟨x,hx⟩ := residue_limit v
  refine ⟨x,fun i => hx _ (hp i) _ ⟨i,fun j hj => ?_⟩⟩
  suffices h : q i ∣ q j ∧ (q i:ℤ) ∣ v j-v i from h.2
  induction j,hj using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    refine ⟨dvd_trans ih.1 (hd j),?_⟩
    have d : (q i:ℤ) ∣ (q j:ℤ) := by exact_mod_cast ih.1
    simpa using dvd_add (dvd_trans d (hv j)) ih.2

#print axioms residue_limit
#print axioms residue_chain
end LocalTransfer.Dyadic.Profile
