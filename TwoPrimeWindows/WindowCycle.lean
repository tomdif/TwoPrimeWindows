module
public import TwoPrimeWindows.WindowLinks

/-!
# Realizing exactly one directed cycle

The construction works for every choice of reduced numerators. It
uses the smallest possible common period under pairwise invariance.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Windows

open Finset
open scoped Classical

variable {ι : Type*} {S T : Finset ι} {q d s r : ι → ℕ} {P p : ℕ} {i j k : ι} {f g : ι → ι}

theorem Pattern.edge (ha : Pattern S s g) (ht : Tour S f g) (hw : Widths S r s)
    (hi : i ∈ S) : Edge (link s g s) (link s g r) i (f i) := by
  obtain ⟨p,hp⟩ := ha.active i hi
  have hd := (part_iff (hw.positive hi) hp.1).mpr hp
  have hv : p ∣ (link s g s i).gcd (link s g s (f i)) := by
    apply Nat.dvd_gcd (dvd_mul_of_dvd_left hp.2.1 _)
    rw [link,ht.left i hi]
    exact dvd_mul_of_dvd_right hd _
  refine ⟨ht.move i hi,fun he => ?_⟩
  rcases hp.1.dvd_mul.mp (hv.trans he) with hr|hm
  · have hu := Nat.dvd_gcd hp.2.1 hr
    rw [(hw.reduced i hi).gcd_eq_one] at hu
    exact hp.1.not_dvd_one hu
  · exact hp.2.2 (hm.trans (part_dvd ..))

private lemma locate (ha : Pattern S s g) (ht : Tour S f g) (hw : Widths S r s)
    (hi : i ∈ S) (hj : j ∈ S) (hu : Assigned s g i p) (hd : p ∣ link s g s j) :
    i = j ∨ i = g j := by
  have hh : Assigned s g j p ∨ Assigned s g (g j) p := by
    rcases hu.1.dvd_mul.mp hd with hs|hm
    · exact ha.cover j hj p hu.1 hs
    · exact Or.inr ((part_iff (hw.positive (ht.prev j hj)) hu.1).mp hm)
  exact hh.imp (ha.unique i hi j hj p hu) (ha.unique i hi _ (ht.prev j hj) p hu)

private lemma incoming (ht : Tour S f g) (hw : Widths S r s)
    (hi : i ∈ S) (hu : Assigned s g (g i) p) :
    (link s g s (g i)).factorization p ≤ (link s g r i).factorization p := by
  have hp := hw.positive (ht.prev i hi)
  have hq := hw.positive (ht.prev _ (ht.prev i hi))
  have hn : ¬ p ∣ part s g (g (g i)) := fun hd => hu.2.2 (hd.trans (part_dvd ..))
  rw [link,link,Nat.factorization_mul hp.ne' (part_pos hq g).ne',
    Nat.factorization_mul (hw.pos i hi).ne' (part_pos hp g).ne',
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hn,
    part_value s g (g i)]
  simp only [hu.2.2,not_false_eq_true,↓reduceIte,add_zero,Nat.le_add_left]

theorem Pattern.follows (ha : Pattern S s g) (ht : Tour S f g) (hw : Widths S r s) :
    Follows S (link s g s) (link s g r) f := by
  intro i hi j hj
  refine ⟨fun he => ?_,fun h => h ▸ ha.edge ht hw hi⟩
  have h := ht.valid hw
  obtain ⟨p,hp,hd,hu⟩ := h.witness hi hj he
  rw [(linked_widths S r s g).denom_eq hw h hi] at hd
  have hv : p ∣ link s g s j := by
    by_contra hn
    rw [Nat.factorization_eq_zero_of_not_dvd hn] at hu
    exact Nat.not_lt_zero _ hu
  rcases ha.cover i hi p hp hd with hi'|hg
  · have heq := (locate ha ht hw hi hj hi' hv).resolve_left he.1
    rw [heq,ht.right j hj]
  · rcases locate ha ht hw (ht.prev i hi) hj hg hv with heq|heq
    · rw [← heq] at hu
      exact (hu.not_ge (incoming ht hw hi hg)).elim
    · exact (he.1 ((ht.right i hi).symm.trans
        ((congrArg f heq).trans (ht.right j hj)))).elim

end LocalTransfer.Dyadic.Profile.Windows
