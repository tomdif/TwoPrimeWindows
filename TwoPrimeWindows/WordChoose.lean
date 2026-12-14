module
public import TwoPrimeWindows.WordLocal

/-!
# Selecting witnesses for a prime power

First divide by the smallest prime power shared by the entries.
For an odd prime we can fix a pair once and keep any larger subset.
For two, a single extra insertion can restore even parity after the
choice of a first odd entry.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Words

open Finset
open scoped Classical

variable {ι : Type*} {S T U : Finset ι} {a b : ι → ℕ} {i j : ι} {m n p e : ℕ}

private lemma normalize (hp : p.Prime) (ht : S.Nonempty) (ha : ∀ i ∈ S, a i ≠ 0)
    (hs : p^e ∣ ∑ i ∈ S, a i) :
    (∀ i ∈ S, p^e ∣ a i) ∨
    ∃ (b : ι → ℕ) (w : ℕ) (i : ι), i ∈ S ∧ ¬ p ∣ b i ∧
      p ∣ (∑ j ∈ S, b j) ∧ ∀ j ∈ S, a j = w*b j := by
  obtain ⟨i,hi,hm⟩ := S.exists_min_image (fun i => (a i).factorization p) ht
  let k := (a i).factorization p
  by_cases hu : e ≤ k
  · exact Or.inl fun j hj => (hp.pow_dvd_iff_le_factorization (ha j hj)).mpr
      (hu.trans (hm j hj))
  right
  let b := fun j => a j / p^k
  have hh (j : ι) (hj : j ∈ S) : a j = p^k*b j :=
    (Nat.mul_div_cancel' ((hp.pow_dvd_iff_le_factorization (ha j hj)).mpr (hm j hj))).symm
  refine ⟨b,p^k,i,hi,?_,?_,hh⟩
  · intro hd
    have he : p^(k+1) ∣ a i := by
      rw [hh i hi,pow_succ]
      exact Nat.mul_dvd_mul (dvd_refl _) hd
    exact (Nat.not_succ_le_self k)
      ((hp.pow_dvd_iff_le_factorization (ha i hi)).mp he)
  · have hd : p^(k+1) ∣ ∑ j ∈ S, a j :=
      (pow_dvd_pow p (by omega : k+1 ≤ e)).trans hs
    have hu : (∑ j ∈ S, a j) = p^k * ∑ j ∈ S, b j := by
      rw [mul_sum]
      exact sum_congr rfl hh
    rw [hu,pow_succ] at hd
    exact (Nat.mul_dvd_mul_iff_left (Nat.pow_pos hp.pos)).mp hd

private lemma other (hs : p ∣ ∑ i ∈ S, b i) (ht : T ⊆ S)
    (hn : ¬ p ∣ ∑ i ∈ T, b i) : ∃ j ∈ S \ T, ¬ p ∣ b j := by
  by_contra h
  have hd : p ∣ ∑ i ∈ S \ T, b i :=
    dvd_sum fun j hj => of_not_not fun he => h ⟨j,hj,he⟩
  rw [← sum_sdiff ht,← Nat.dvd_add_iff_right hd] at hs
  exact hn hs

theorem odd_pair (hp : p.Prime) (ho : p ≠ 2)
    (ht : S.Nonempty) (ha : ∀ i ∈ S, a i ≠ 0) (hs : p^e ∣ ∑ i ∈ S, a i) :
    ∃ T ⊆ S, T.Nonempty ∧ T.card ≤ 2 ∧ ∀ U, T ⊆ U → U ⊆ S → Relation U a (p^e) := by
  rcases normalize hp ht ha hs with hall|⟨b,w,i,hi,hu,hd,he⟩
  · obtain ⟨i,hi⟩ := ht
    exact ⟨{i},singleton_subset_iff.mpr hi,singleton_nonempty _,by simp,
      fun _ _ hv => .plain (dvd_sum fun j hj => hall j (hv hj))⟩
  obtain ⟨j,hj,hv⟩ := other hd (singleton_subset_iff.mpr hi) (by simpa using hu)
  obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
  have hne : i ≠ j := fun h => hn (mem_singleton.mpr h.symm)
  have hb : ({i,j} : Finset ι) ⊆ S := by
    intro k hk
    rcases mem_insert.mp hk with rfl|h
    · exact hi
    · rwa [mem_singleton.mp h]
  refine ⟨{i,j},hb,⟨i,mem_insert_self ..⟩,(card_pair hne).le,fun U hg hh => ?_⟩
  exact (odd hp ho (hg (mem_insert_self ..)) (hg (mem_insert_of_mem (mem_singleton_self _)))
      hne hu hv).scale (fun k hk => he k (hh hk))

theorem at_two (ht : S.Nonempty) (ha : ∀ i ∈ S, a i ≠ 0)
    (hs : 2^e ∣ ∑ i ∈ S, a i) (hv : T ⊆ S) :
    ∃ U, T ⊆ U ∧ U ⊆ S ∧ U.Nonempty ∧ U.card ≤ T.card + 2 ∧ Relation U a (2^e) := by
  have aux (i : ι) (hi : i ∈ S) : insert i T ⊆ S := by
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact hi
    · exact hv hj
  rcases normalize Nat.prime_two ht ha hs with hall|⟨b,w,i,hi,hu,hd,he⟩
  · obtain ⟨i,hi⟩ := ht
    exact ⟨insert i T,subset_insert ..,aux i hi,⟨i,mem_insert_self ..⟩,
      (card_insert_le ..).trans (by omega),
      .plain (dvd_sum fun j hj => hall j (aux i hi hj))⟩
  let V := insert i T
  have hi' : i ∈ V := mem_insert_self ..
  have he' : V ⊆ S := aux i hi
  have hc : V.card ≤ T.card+1 := card_insert_le ..
  by_cases hz : 2 ∣ ∑ i ∈ V, b i
  · exact ⟨V,subset_insert ..,he',⟨i,hi'⟩,by omega,
      (even hi' hu hz).scale (fun k hk => he k (he' hk))⟩
  obtain ⟨j,hj,hn⟩ := other hd he' hz
  obtain ⟨hj,hnj⟩ := mem_sdiff.mp hj
  have he'' : insert j V ⊆ S := by
    intro k hk
    rcases mem_insert.mp hk with rfl|hk
    · exact hj
    · exact he' hk
  have hvi : i ∈ insert j V := mem_insert_of_mem hi'
  have hf : 2 ∣ ∑ k ∈ insert j V, b k := by
    rw [sum_insert hnj]
    omega
  exact ⟨insert j V,(show T ⊆ V from subset_insert ..).trans (subset_insert ..),
    he'',⟨i,hvi⟩,(card_insert_le ..).trans (by omega),
    (even hvi hu hf).scale fun k hk => he k (he'' hk)⟩

end LocalTransfer.Dyadic.Profile.Words
