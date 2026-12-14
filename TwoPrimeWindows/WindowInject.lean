module
public import TwoPrimeWindows.WindowTour

/-!
# Counts on a cycle of linked windows

If both the current and the next window length divide each period,
a surviving time is determined by its residue at any one of the
lengths. Use the least common period for the count.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Windows

open Finset
open scoped Classical

variable {ι : Type*} {S T : Finset ι} {q d s r : ι → ℕ} {P t u a b : ℕ} {i j k : ι} {f g : ι → ι}

def Inside (S : Finset ι) (q d A : ι → ℕ) (t : ℕ) : Prop :=
  ∀ i ∈ S, 0 < (t+A i)%q i ∧ (t+A i)%q i ≤ d i

theorem hits_card (S : Finset ι) (q d : ι → ℕ) (P : ℕ) (A : ι → ℕ) :
    hits S q d P A = (#{t ∈ range P | Inside S q d A t}:ℤ) := by
  rw [← sum_boole]
  apply sum_congr rfl
  intro t _
  by_cases h : Inside S q d A t
  · simp only [h,↓reduceIte]
    exact prod_eq_one fun i hi => by simp [block,h i hi]
  · simp only [h,↓reduceIte]
    unfold Inside at h
    push Not at h
    obtain ⟨i,hi,hd⟩ := h
    apply prod_eq_zero hi
    unfold block
    split <;> first | rfl | omega

lemma Tour.all (ht : Tour S f g) {R : ι → Prop} (hi : i ∈ S) (ha : R i)
    (step : ∀ j ∈ S, R j → R (f j)) : ∀ j ∈ S, R j := by
  let T := S.filter R
  have hf : T ⊆ S := filter_subset ..
  have he : S ⊆ T := by
    by_contra hn
    obtain ⟨j,hj,hg⟩ := ht.exit T ⟨hf,hn⟩ ⟨i,mem_filter.mpr ⟨hi,ha⟩⟩
    exact hg (mem_filter.mpr ⟨ht.next _ (hf hj),step _ (hf hj) (mem_filter.mp hj).2⟩)
  exact fun _ hj => (mem_filter.mp (he hj)).2

/-- Use a full least period. Require both adjacent lengths to divide
each period, and require each window to be nonempty and proper. -/
structure Linked (S : Finset ι) (q d : ι → ℕ) (f : ι → ι) (P : ℕ) : Prop extends
    Valid S q d P where
  here : ∀ i ∈ S, d i ∣ q i
  later : ∀ i ∈ S, d (f i) ∣ q i
  least : ∀ N : ℕ, 0 < N → (∀ i ∈ S, q i ∣ N) → P ≤ N

lemma Linked.same (hl : Linked S q d f P) (ha : t < P) (hb : u < P)
    (he : ∀ i ∈ S, t ≡ u [MOD q i]) : t = u := by
  rcases lt_trichotomy t u with h|h|h
  · have h' := hl.least (u-t) (by omega) (fun i hi =>
      (Nat.modEq_iff_dvd' h.le).mp (he i hi))
    omega
  · exact h
  · have h' := hl.least (t-u) (by omega) (fun i hi =>
      (Nat.modEq_iff_dvd' h.le).mp (he i hi).symm)
    omega

private lemma decode {r m : ℕ} (hd : m ∣ r)
    (ht : 0 < (t+a)%r ∧ (t+a)%r ≤ m) (hu : 0 < (u+a)%r ∧ (u+a)%r ≤ m)
    (hn : t ≡ u [MOD m]) : t ≡ u [MOD r] := by
  have hs : (t+a)%r ≡ (u+a)%r [MOD m] := by
    rw [Nat.ModEq,Nat.mod_mod_of_dvd _ hd,Nat.mod_mod_of_dvd _ hd]
    exact hn.add_right a
  have he : (t+a)%r = (u+a)%r := hs.eq_of_abs_lt (by rw [abs_lt]; omega)
  exact (Nat.ModEq.refl a).add_right_cancel he

theorem Linked.inject (hl : Linked S q d f P) (ht : Tour S f g)
    (hi : i ∈ S) {A : ι → ℕ} (ha : t < P) (hb : u < P)
    (h₁ : Inside S q d A t) (h₂ : Inside S q d A u)
    (he : t % d i = u % d i) : t = u := by
  have hv : ∀ j ∈ S, t ≡ u [MOD d j] :=
    ht.all (R := fun j => t ≡ u [MOD d j]) hi he fun j hj hh =>
      (decode (hl.here j hj) (h₁ j hj) (h₂ j hj) hh).of_dvd (hl.later j hj)
  exact hl.same ha hb fun j hj =>
    decode (hl.here j hj) (h₁ j hj) (h₂ j hj) (hv j hj)

theorem Linked.upper (hl : Linked S q d f P) (ht : Tour S f g)
    (hi : i ∈ S) (A : ι → ℕ) : hits S q d P A ≤ (d i:ℤ) := by
  rw [hits_card,Int.ofNat_le]
  apply le_trans _ (card_range (d i)).le
  apply card_le_card_of_injOn (fun t => t % d i)
  · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ (hl.size _ hi))
  · intro t ha u hb he
    obtain ⟨ht',h₁⟩ := mem_filter.mp ha
    obtain ⟨hu,h₂⟩ := mem_filter.mp hb
    exact hl.inject ht hi (mem_range.mp ht') (mem_range.mp hu) h₁ h₂ he

end LocalTransfer.Dyadic.Profile.Windows
