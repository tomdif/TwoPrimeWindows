module
public import TwoPrimeWindows.WindowTour

/-!
# Which denominators can form a minimal obstruction?

Assign a prime to i when it divides the reduced denominator at i
but not the one immediately before it. In a minimal obstruction
every position receives a prime. Each prime is assigned just once
and occurs only there and possibly at the next position.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Windows

open Finset
open scoped Classical

variable {ι : Type*} {S T : Finset ι} {q d s r : ι → ℕ} {P p : ℕ} {i j k : ι} {f g : ι → ι}

def Assigned (s : ι → ℕ) (g : ι → ι) (i : ι) (p : ℕ) : Prop :=
  p.Prime ∧ p ∣ s i ∧ ¬ p ∣ s (g i)

structure Pattern (S : Finset ι) (s : ι → ℕ) (g : ι → ι) : Prop where
  active : ∀ i ∈ S, ∃ p, Assigned s g i p
  unique : ∀ i ∈ S, ∀ j ∈ S, ∀ p, Assigned s g i p → Assigned s g j p → i = j
  cover : ∀ i ∈ S, ∀ p : ℕ, p.Prime → p ∣ s i → Assigned s g i p ∨ Assigned s g (g i) p

lemma Tour.down (ht : Tour S f g) (hf : Follows S q d f) (h : Valid S q d P)
    (hi : i ∈ S) (hp : p.Prime) (hd : p ∣ denom q d i) :
    (q (g i)).factorization p ≤ (d i).factorization p := by
  apply h.le_of_no_edge hi (ht.prev i hi) (ht.ne_prev hi) _ p ((h.prime hi hp).mp hd)
  exact fun he => ht.forward i hi ((hf i hi _ (ht.prev i hi)).mp he)

/-- A prime witnessing a forward edge cannot divide the denominator
at the preceding position. -/
theorem Tour.assigned (ht : Tour S f g) (hf : Follows S q d f) (h : Valid S q d P)
    (hi : i ∈ S) (hp : p.Prime) (hd : p ∣ denom q d i)
    (he : (d i).factorization p < (q (f i)).factorization p) :
    Assigned (denom q d) g i p := by
  refine ⟨hp,hd,fun hv => ?_⟩
  have hn : ¬ Edge q d (g i) (f i) := by
    intro hg
    exact ht.move i hi ((ht.right i hi).symm.trans
      ((hf _ (ht.prev i hi) _ (ht.next i hi)).mp hg))
  have hl := (h.prime (ht.prev i hi) hp).mp hv
  have hm := h.le_of_no_edge (ht.prev i hi) (ht.next i hi)
    (ht.forward i hi).symm hn p hl
  exact (he.trans_le hm).not_ge (hl.le.trans (ht.down hf h hi hp hd))

theorem Tour.pattern (ht : Tour S f g) (hf : Follows S q d f) (h : Valid S q d P) :
    Pattern S (denom q d) g := by
  constructor
  · intro i hi
    have he := (hf i hi _ (ht.next i hi)).mpr rfl
    obtain ⟨p,hp,hd,hu⟩ := h.witness hi (ht.next i hi) he
    exact ⟨p,ht.assigned hf h hi hp hd hu⟩
  · intro i hi j hj p ha hb
    by_contra hn
    have hu := (h.prime hi ha.1).mp ha.2.1
    have hv := (h.prime hj hb.1).mp hb.2.1
    have he : ¬ Edge q d i j := by
      intro he
      apply hb.2.2
      rw [← (hf i hi j hj).mp he,ht.left i hi]
      exact ha.2.1
    have hf' : ¬ Edge q d j i := by
      intro he
      apply ha.2.2
      rw [← (hf j hj i hi).mp he,ht.left j hj]
      exact hb.2.1
    have hl := h.le_of_no_edge hi hj hn he p hu
    have hm := h.le_of_no_edge hj hi (Ne.symm hn) hf' p hv
    omega
  · intro i hi p hp hd
    by_cases hv : p ∣ denom q d (g i)
    · right
      have ht' := (h.prime hi hp).mp hd
      have hn := (h.prime (ht.prev i hi) hp).mp hv
      apply ht.assigned hf h (ht.prev i hi) hp hv
      rw [ht.right i hi]
      exact hn.trans ((ht.down hf h hi hp hd).trans_lt ht')
    · exact Or.inl ⟨hp,hd,hv⟩

end LocalTransfer.Dyadic.Profile.Windows
