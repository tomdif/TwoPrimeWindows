module
public import TwoPrimeWindows.WindowInverse
public import TwoPrimeWindows.WindowRange

/-!
# Sharp counts for the construction at reciprocal widths

With numerator one in every window, a single sliding window
attains every count from zero to the smallest assigned part.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Windows

open Finset
open scoped Classical

variable {ι : Type*} {S T : Finset ι} {q d s r : ι → ℕ} {P p : ℕ} {i j k : ι} {f g : ι → ι}

/-- The lengths at reciprocal widths are the incoming parts. -/
noncomputable def lengths (s : ι → ℕ) (g : ι → ι) (i : ι) := part s g (g i)

private lemma equal_lengths (s : ι → ℕ) (g : ι → ι) :
    link s g (fun _ => 1) = lengths s g := by
  funext i
  simp [link,lengths]

theorem Pattern.linked (ha : Pattern S s g) (ht : Tour S f g)
    (hw : Widths S (fun _ => 1) s) :
    Linked S (link s g s) (lengths s g) f (∏ i ∈ S, s i) := by
  have hv := ht.valid hw
  have hh := ha.follows ht hw
  have he := linked_widths S (fun _ => 1) s g
  rw [equal_lengths] at hv hh he
  refine ⟨hv,fun i _ => dvd_mul_left ..,fun i hi => ?_,fun N hn hd => ?_⟩
  · rw [lengths,ht.left i hi]
    exact dvd_mul_of_dvd_left (part_dvd ..) _
  · have hv' : Valid S (link s g s) (lengths s g) N := ⟨hn,hv.size,hv.lt,hd⟩
    have hu := ((ht.minimal hh).no_pair ht.size).period hv'
    have hs (i : ι) (hi : i ∈ S) := he.denom_eq hw hv' hi
    rw [prod_congr rfl hs] at hu
    exact Nat.le_of_dvd hn hu

theorem Pattern.not_dvd (ha : Pattern S s g)
    (hw : Widths S (fun _ => 1) s) (hi : i ∈ S) : ¬ part s g i ∣ part s g (g i) := by
  obtain ⟨p,hp⟩ := ha.active i hi
  have he := (part_iff (hw.positive hi) hp.1).mpr hp
  exact fun hd => hp.2.2 (he.trans (hd.trans (part_dvd ..)))

theorem Pattern.slide (ha : Pattern S s g) (ht : Tour S f g)
    (hw : Widths S (fun _ => 1) s) (hi : i ∈ S)
    (hm : ∀ j ∈ S, part s g i ≤ part s g j) {h : ℕ} (hh : h ≤ part s g i) :
    hits S (link s g s) (lengths s g) (∏ j ∈ S, s j) (moveOne (link s g s) i h) =
    ((part s g i - h : ℕ):ℤ) := by
  have he : lengths s g (f i) = part s g i := by rw [lengths,ht.left i hi]
  rw [← he] at hh ⊢
  apply (ha.linked ht hw).slide ht hi _ _ hh
  · exact fun j hj => he.le.trans (hm _ (ht.prev j hj))
  · rw [he]
    exact ha.not_dvd hw hi

theorem Pattern.spectrum (ha : Pattern S s g) (ht : Tour S f g)
    (hw : Widths S (fun _ => 1) s) (hi : i ∈ S)
    (hm : ∀ j ∈ S, part s g i ≤ part s g j) (n : ℕ) :
    (∃ A, hits S (link s g s) (lengths s g) (∏ j ∈ S, s j) A = (n:ℤ)) ↔
    n ≤ part s g i := by
  have he : lengths s g (f i) = part s g i := by rw [lengths,ht.left i hi]
  rw [← he]
  apply (ha.linked ht hw).spectrum ht hi
  · exact fun j hj => he.le.trans (hm _ (ht.prev j hj))
  · rw [he]
    exact ha.not_dvd hw hi

end LocalTransfer.Dyadic.Profile.Windows
