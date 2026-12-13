module
public import TwoPrimeWindows.TreeRuns

/-!
# Keeping the next cut within a square

Each closing point certifies a whole prefix. Intermediate points
can provide the same certificate even if the full list is long.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Paired

open _root_.LocalTransfer.Dyadic.Profile.Tree Finset

/-- Every cutoff internal to the segment has a larger local cut
by its square. The cut is also a multiple of the incoming end. -/
def NearCuts (P T : ℕ) (A : Finset ℕ) : Prop :=
  ∀ X, P ≤ X → X < T → ∃ q ∈ A, X < q ∧ q ≤ X^2 ∧ P ∣ q ∧
    ∀ v ∈ A, v ≤ q → v ∣ q

variable {P T F G R : ℕ} {A B : Finset ℕ}

lemma near_of_end (h : Segment F P T A) (he : T ≤ P^2) : NearCuts P T A := by
  intro X hl hu
  exact ⟨T,h.last,hu,he.trans (Nat.pow_le_pow_left hl _),h.span,
    fun q hq _ => (h.holds _ hq).2.1⟩

lemma NearCuts.append (h : NearCuts P T A) (k : NearCuts T R B)
    (ha : Segment F P T A) (hb : Segment G T R B) : NearCuts P R (A ∪ B) := by
  intro X hl hu
  rcases lt_or_ge X T with hx|hx
  · obtain ⟨q,hq,h₁,h₂,hd,hp⟩ := h X hl hx
    have ht := Nat.le_of_dvd ha.pos (ha.holds _ hq).2.1
    refine ⟨q,mem_union_left _ hq,h₁,h₂,hd,?_⟩
    intro v hv he
    rcases mem_union.mp hv with hv|hv
    · exact hp v hv he
    · exact ((hb.holds _ hv).1.not_ge (he.trans ht)).elim
  obtain ⟨q,hq,h₁,h₂,hd,hp⟩ := k X hx hu
  refine ⟨q,mem_union_right _ hq,h₁,h₂,dvd_trans ha.span hd,?_⟩
  intro v hv he
  rcases mem_union.mp hv with hv|hv
  · exact dvd_trans (ha.holds _ hv).2.1 hd
  · exact hp v hv he

end LocalTransfer.Dyadic.Profile.Paired
