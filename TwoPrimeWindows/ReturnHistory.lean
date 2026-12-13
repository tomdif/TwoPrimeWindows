module
public import TwoPrimeWindows.ReturnGame
public import TwoPrimeWindows.ReturnLayers
public import Mathlib.Data.Finset.Prod

/-!
# Counting the single-position deletions

History is the invariant at the steps where just one position is
deleted. Arbitrary extra deletions between those steps are allowed.
The next decision has no future family or witness as an argument.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
open scoped Classical

def smallSets (V : Finset ℕ) (m : ℕ) : Finset (Finset ℕ) :=
  V.powerset.filter fun A => A.card ≤ m

variable {V D I A C : Finset ℕ} {S : Finset (Finset ℕ)} {m n K H L u : ℕ}
  {P : Finset ℕ → ℕ → Prop}

@[simp] lemma mem_smallSets : A ∈ smallSets V m ↔ A ⊆ V ∧ A.card ≤ m := by
  simp [smallSets]

lemma smallSets_bound (V : Finset ℕ) (m : ℕ) :
    (smallSets V m).card ≤ (V.card+1)^m := by
  induction m with
  | zero =>
    have h : smallSets V 0 ⊆ {∅} := by
      intro a ha
      simpa using (mem_smallSets.mp ha).2
    simpa using card_le_card h
  | succ m ih =>
    let pairs := V ×ˢ smallSets V m
    let f := fun a : ℕ × Finset ℕ => insert a.1 a.2
    have h : smallSets V (m+1) ⊆ insert ∅ (pairs.image f) := by
      intro a ha
      obtain ⟨hsub,hc⟩ := mem_smallSets.mp ha
      rcases a.eq_empty_or_nonempty with he|⟨j,hj⟩
      · exact mem_insert.mpr (.inl he)
      · have hm : a.erase j ∈ smallSets V m := by
          rw [mem_smallSets,card_erase_of_mem hj]
          exact ⟨(erase_subset ..).trans hsub,by omega⟩
        exact mem_insert.mpr (.inr (mem_image.mpr
          ⟨(j,a.erase j),mem_product.mpr ⟨hsub hj,hm⟩,insert_erase hj⟩))
    apply (card_le_card h).trans
    apply (card_insert_le ..).trans
    apply (Nat.add_le_add_right card_image_le _).trans
    unfold pairs
    rw [card_product,pow_succ',Nat.succ_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.pow_pos (by omega))

noncomputable def candidates (P : Finset ℕ → ℕ → Prop) (V : Finset ℕ) (H K L : ℕ)
    (S : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  (smallSets V (K*L)).filter fun A => ∀ C ∈ S, Adequate P H L A C

@[simp] lemma mem_candidates : A ∈ candidates P V H K L S ↔
    (A ⊆ V ∧ A.card ≤ K*L) ∧ ∀ C ∈ S, Adequate P H L A C := by
  simp [candidates]

structure History (P : Finset ℕ → ℕ → Prop) (V : Finset ℕ) (H K L : ℕ)
    (S : Finset (Finset ℕ)) (D : Finset ℕ) (n : ℕ) : Prop where
  nested : Nested S
  inside : ∀ C ∈ S, C ⊆ V
  decay : potential (band H) D (candidates P V H K L S) ≤
    (2047/2048)^n*potential (band H) ∅ (smallSets V (K*L))

lemma History.start : History P V H K L ∅ ∅ 0 := by
  refine ⟨by simp [Nested],by simp,?_⟩
  simp [candidates]

/-- The distribution only has to hit candidates adequate for the current
input. Positions already removed are forbidden, but nothing is assumed
about the later inputs. -/
theorem History.advance (h : History P V H K L S D n)
    (hs : C ⊆ V) (hc : ∀ T ∈ S, C ⊆ T) (hd : Disjoint I D)
    (hl : Hits (band H) I (candidates P V H K L {C})) :
    ∃ j ∈ I, History P V H K L (insert C S) (insert j D) (n+1) := by
  have hsub : candidates P V H K L (insert C S) ⊆ candidates P V H K L S := by
    intro a ha
    obtain ⟨ha,hw⟩ := mem_candidates.mp ha
    exact mem_candidates.mpr ⟨ha,fun T ht => hw T (mem_insert_of_mem ht)⟩
  have hh : Hits (band H) I (candidates P V H K L (insert C S)) := by
    obtain ⟨p,hp,h₁,h₂⟩ := hl
    refine ⟨p,hp,h₁,fun a ha => h₂ a ?_⟩
    obtain ⟨ha,hw⟩ := mem_candidates.mp ha
    exact mem_candidates.mpr ⟨ha,by simpa using hw C (mem_insert_self ..)⟩
  obtain ⟨j,hj,hp⟩ := choose_position _ hh hsub hd
  refine ⟨j,hj,?_,?_,?_⟩
  · intro U hu T ht
    rcases mem_insert.mp hu with eu|hu'
    · subst U
      rcases mem_insert.mp ht with et|ht'
      · subst T; exact .inl subset_rfl
      · exact .inl (hc _ ht')
    · rcases mem_insert.mp ht with et|ht'
      · subst T; exact .inr (hc _ hu')
      · exact h.nested _ hu' _ ht'
  · intro T ht
    rcases mem_insert.mp ht with rfl|ht
    · exact hs
    · exact h.inside _ ht
  · rw [pow_succ',mul_assoc]
    exact hp.trans (mul_le_mul_of_nonneg_left h.decay (by norm_num))

/-- The bound uses only the extension rule and a bound on the size of
the initial set. In particular this estimate holds for every prefix. -/
theorem History.bound (h : History P V H K L S D n)
    (E : ExtensionRule P V K) (hu : V.card+1 ≤ 2^u) :
    n < 2048*(u*(K*L)+(2*H+1)*(K*L)+1) := by
  obtain ⟨A,ha,hl,hc⟩ := E.layers h.nested h.inside H L
  have hm : A ∈ candidates P V H K L S := mem_candidates.mpr ⟨⟨ha,hl⟩,hc⟩
  have hn := (band_size H A).trans (Nat.mul_le_mul_left (2*H+1) hl)
  have hcard : (smallSets V (K*L)).card ≤ 2^(u*(K*L)) := by
    rw [pow_mul]
    exact (smallSets_bound _ _).trans (Nat.pow_le_pow_left hu _)
  exact position_bound (band H) hm hn hcard h.decay

end TwoPrimeWindows.Returns
