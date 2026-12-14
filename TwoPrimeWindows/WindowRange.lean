module
public import TwoPrimeWindows.WindowInject
public import TwoPrimeWindows.WindowSlide

/-!
# The full range of counts from moving one window

Let m be the shortest length. If m does not divide the preceding
length, translating the preceding window by h places leaves exactly
the times h through m-1 in the first period.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Windows

open Finset
open scoped Classical

variable {ι : Type*} {S T : Finset ι} {q d s r : ι → ℕ} {P t u h : ℕ} {i j k : ι} {f g : ι → ι}

/-- All windows begin at zero except the window at i, which begins at h. -/
noncomputable def moveOne (q : ι → ℕ) (i : ι) (h : ℕ) (j : ι) : ℕ :=
  if j = i then q i - h + 1 else 1

theorem Linked.interval (hl : Linked S q d f P) (ht : Tour S f g) (hi : i ∈ S)
    (hm : ∀ j ∈ S, d (f i) ≤ d j) (hn : ¬ d (f i) ∣ d i)
    (hh : h ≤ d (f i)) (hp : t < P) :
    Inside S q d (moveOne q i h) t ↔ h ≤ t ∧ t < d (f i) := by
  have hq : h + d i ≤ q i := (Nat.add_le_add_right (hh.trans (hm i hi)) _).trans
    (twice_le_period (hl.here i hi) (hl.lt i hi))
  constructor
  · intro he
    let u := t % d (f i)
    have hu : u < d (f i) := Nat.mod_lt _ (hl.size _ (ht.next i hi))
    have hv (j : ι) (hj : j ∈ S) : u < d j := hu.trans_le (hm j hj)
    have simple (j : ι) (hj : j ∈ S) (hne : j ≠ i) (hd : t%d j = u) : t%q j = u := by
      have ha := he j hj
      simp only [moveOne,hne,↓reduceIte] at ha
      have hb := (initial (hl.lt j hj)).mp ha
      rw [← hd,← Nat.mod_mod_of_dvd t (hl.here j hj),Nat.mod_eq_of_lt hb]
    have hall : ∀ j ∈ S, t%d j = u := by
      apply ht.all (R:=fun j => t%d j = u) (ht.next i hi) rfl
      intro j hj hd
      by_cases hne : j = i
      · rw [hne]
      · rw [← Nat.mod_mod_of_dvd t (hl.later j hj),simple j hj hne hd,
          Nat.mod_eq_of_lt (hv _ (ht.next j hj))]
    have hit := he i hi
    simp only [moveOne,↓reduceIte] at hit
    obtain ⟨h₁,h₂⟩ := (shifted (hl.lt i hi) hq).mp hit
    have key : t%q i = u := by
      apply two_remainders hn (h₂.trans_le (Nat.add_le_add_right (hh.trans (hm i hi)) _))
        (hv i hi)
      · rw [Nat.ModEq,Nat.mod_mod_of_dvd t (hl.here i hi),hall i hi,Nat.mod_eq_of_lt (hv i hi)]
      · rw [Nat.ModEq,Nat.mod_mod_of_dvd t (hl.later i hi),Nat.mod_eq_of_lt hu]
    have hu' : u < P := (hv i hi).trans ((hl.lt i hi).trans_le
      (Nat.le_of_dvd hl.pos (hl.dvd i hi)))
    have eq : t = u := by
      apply hl.same hp hu'
      intro j hj
      rw [Nat.ModEq,Nat.mod_eq_of_lt ((hv j hj).trans (hl.lt j hj))]
      by_cases hne : j = i
      · rwa [hne]
      · exact simple j hj hne (hall j hj)
    exact eq.symm ▸ (show h ≤ u ∧ u < d (f i) from ⟨h₁.trans_eq key,hu⟩)
  · rintro ⟨ha,hb⟩ j hj
    have he := hb.trans_le (hm j hj)
    have hv := he.trans (hl.lt j hj)
    by_cases hne : j = i
    · subst j
      simp only [moveOne,↓reduceIte]
      rw [shifted (hl.lt i hi) hq,Nat.mod_eq_of_lt hv]
      omega
    · simp only [moveOne,hne,↓reduceIte,initial (hl.lt j hj),Nat.mod_eq_of_lt hv,he]

theorem Linked.slide (hl : Linked S q d f P) (ht : Tour S f g) (hi : i ∈ S)
    (hm : ∀ j ∈ S, d (f i) ≤ d j) (hn : ¬ d (f i) ∣ d i) (hh : h ≤ d (f i)) :
    hits S q d P (moveOne q i h) = ((d (f i) - h : ℕ):ℤ) := by
  have hj := ht.next i hi
  have hp := (hl.lt _ hj).trans_le (Nat.le_of_dvd hl.pos (hl.dvd _ hj))
  have he : {t ∈ range P | Inside S q d (moveOne q i h) t} =
      range (d (f i)) \ range h := by
    ext t
    simp only [mem_filter,mem_range,mem_sdiff]
    by_cases hu : t < P
    · rw [hl.interval ht hi hm hn hh hu]
      omega
    · omega
  rw [hits_card,he,card_sdiff_of_subset (range_mono hh),card_range,card_range]

theorem Linked.spectrum (hl : Linked S q d f P) (ht : Tour S f g) (hi : i ∈ S)
    (hm : ∀ j ∈ S, d (f i) ≤ d j) (hn : ¬ d (f i) ∣ d i) (n : ℕ) :
    (∃ A, hits S q d P A = (n:ℤ)) ↔ n ≤ d (f i) := by
  constructor
  · rintro ⟨A,ha⟩
    have he := hl.upper ht (ht.next i hi) A
    omega
  · intro he
    refine ⟨moveOne q i (d (f i)-n),?_⟩
    rw [hl.slide ht hi hm hn (Nat.sub_le ..),Nat.sub_sub_self he]

end LocalTransfer.Dyadic.Profile.Windows
