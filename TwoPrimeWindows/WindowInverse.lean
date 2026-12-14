module
public import TwoPrimeWindows.WindowCycle

/-!
# Exactly which widths and common periods permit a first failure?

Only the reduced denominators matter. For three or more positions
the period must be divisible by their product. The assigned-prime
criterion and that divisibility are together sufficient.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Windows

open Finset
open scoped Classical

variable {ι : Type*} {S T : Finset ι} {q d s r : ι → ℕ} {P p : ℕ} {i j k : ι} {f g : ι → ι}

/-- The full family varies under translation and every proper one is invariant. -/
def First (S : Finset ι) (q d : ι → ℕ) (P : ℕ) : Prop :=
  ¬ Flat S q d P ∧ ∀ T ⊂ S, Flat T q d P

/-- A condition on the denominators alone. -/
def Possible (S : Finset ι) (s : ι → ℕ) : Prop :=
  ∃ f g : ι → ι, Tour S f g ∧ Pattern S s g

def Realizable (S : Finset ι) (r s : ι → ℕ) (P : ℕ) : Prop :=
  ∃ q d : ι → ℕ, Valid S q d P ∧ HasWidths S q d r s ∧ First S q d P

theorem first_iff (h : Valid S q d P) : First S q d P ↔ Minimal S q d := by
  refine ⟨fun he => ⟨fun ha => he.1 (ha.flat h),fun T ht =>
    ((he.2 T ht).binary.acyclic (h.sub ht.1))⟩,fun hm =>
    ⟨fun hf => hm.fails (hf.binary.acyclic h),
      fun T ht => (hm.smaller T ht).flat (h.sub ht.1)⟩⟩

lemma Valid.change_period {L : ℕ} (h : Valid S q d P) (hl : 0 < L) (hp : P ∣ L) :
    Valid S q d L :=
  ⟨hl,h.size,h.lt,fun i hi => (h.dvd i hi).trans hp⟩

theorem Possible.build (ha : Possible S s) (hw : Widths S r s) (hp : 0 < P)
    (hd : (∏ i ∈ S, s i) ∣ P) : Realizable S r s P := by
  obtain ⟨f,g,ht,hg⟩ := ha
  have h := (ht.valid hw).change_period hp hd
  exact ⟨_,_,h,linked_widths S r s g,(first_iff h).mpr (ht.minimal (hg.follows ht hw))⟩

lemma Pattern.congr {s' : ι → ℕ} (ha : Pattern S s g) (ht : Tour S f g)
    (he : ∀ i ∈ S, s i = s' i) : Pattern S s' g := by
  have hu (i : ι) (hi : i ∈ S) (p : ℕ) : Assigned s g i p ↔ Assigned s' g i p := by
    simp only [Assigned,he i hi,he _ (ht.prev i hi)]
  constructor
  · intro i hi
    obtain ⟨p,hp⟩ := ha.active i hi
    exact ⟨p,(hu i hi p).mp hp⟩
  · intro i hi j hj p hp hq
    exact ha.unique i hi j hj p ((hu i hi p).mpr hp) ((hu j hj p).mpr hq)
  · intro i hi p hp hd
    rw [← he i hi] at hd
    exact (ha.cover i hi p hp hd).imp (hu i hi p).mp (hu _ (ht.prev i hi) p).mp

/-- The inverse theorem with an arbitrary prescribed common period. -/
theorem classify (hw : Widths S r s) (hc : 2 < S.card) :
    Realizable S r s P ↔ Possible S s ∧ 0 < P ∧ (∏ i ∈ S, s i) ∣ P := by
  refine ⟨fun ha => ?_,fun ha => ha.1.build hw ha.2.1 ha.2.2⟩
  obtain ⟨q,d,h,he,hf⟩ := ha
  have hm := (first_iff h).mp hf
  obtain ⟨f,g,ht,hg⟩ := hm.tour hc
  have hh (i : ι) (hi : i ∈ S) := he.denom_eq hw h hi
  refine ⟨⟨f,g,ht,(ht.pattern hg h).congr ht hh⟩,h.pos,?_⟩
  rw [← prod_congr (s₁:=S) rfl hh]
  exact (hm.no_pair hc).period h

theorem minimum (hw : Widths S r s) (hc : 2 < S.card) :
    (∃ P, Realizable S r s P) ↔ Realizable S r s (∏ i ∈ S, s i) := by
  refine ⟨fun he => ?_,fun he => ⟨_,he⟩⟩
  obtain ⟨P,hp⟩ := he
  exact ((classify hw hc).mp hp).1.build hw
    (prod_pos fun i hi => hw.positive hi) (dvd_refl _)

end LocalTransfer.Dyadic.Profile.Windows
