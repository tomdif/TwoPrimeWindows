module
public import TwoPrimeWindows.RegisterDigits
public import TwoPrimeWindows.RegisterUniform

/-!
# Insert each high digit immediately after its low digit

Any nonempty finite set admits a single cyclic ordering. Subdividing
the outgoing edges at the repeated registers keeps one cycle and
places every possible carry along its own directed edge.
-/
@[expose] public section
noncomputable section
namespace LocalTransfer.Dyadic.Profile.Registers

open Finset
open scoped Classical

open LocalTransfer.Dyadic.Profile.Registers.Cycle

variable {ι : Type*} {p : ℕ} [NeZero p] {e : ι → ℕ}

theorem exists_cycle (ι : Type*) [Fintype ι] [Nonempty ι] :
    ∃ ρ : Equiv.Perm ι, Connected ρ := by
  let n := Fintype.card ι
  let _ : NeZero n := ⟨Fintype.card_pos.ne'⟩
  let E : ι ≃ ZMod n := Fintype.equivOfCardEq (by rw [ZMod.card])
  let ρ := (E.trans (Equiv.addRight 1)).trans E.symm
  refine ⟨ρ,fun S hn hs => ?_⟩
  by_contra! h
  obtain ⟨x,hx⟩ := hn
  have he (m : ℕ) : E.symm (E x + (m : ZMod n)) ∈ S := by
    induction m with
    | zero => simpa using hx
    | succ m ih =>
      have hh := h _ ih
      change E.symm (E (E.symm (E x + m))+1) ∈ S at hh
      simpa only [Equiv.apply_symm_apply,Nat.cast_succ,add_assoc] using hh
  apply hs
  apply eq_univ_of_forall
  intro y
  specialize he (E y-E x).val
  rw [ZMod.natCast_zmod_val,add_sub_cancel,Equiv.symm_apply_apply] at he
  exact he

def flipPos (e : ι → ℕ) : Places e → Places e
  | .inl i => if h : 0 < e i then .inr ⟨i,h⟩ else .inl i
  | .inr j => .inl j.val

lemma flip_twice (j : Places e) : flipPos e (flipPos e j) = j := by
  rcases j with i|⟨i,h⟩
  · by_cases h : 0 < e i <;> simp [flipPos,h]
  · simp [flipPos,h]

def cycle (e : ι → ℕ) (ρ : Equiv.Perm ι) : Equiv.Perm (Places e) :=
  (Equiv.mk (flipPos e) (flipPos e) flip_twice flip_twice).trans
    (Equiv.sumCongr ρ (Equiv.refl (High e)))

lemma cycle_high (ρ : Equiv.Perm ι) (j : High e) :
    cycle e ρ (.inr j) = .inl (ρ j.val) := rfl

lemma cycle_pair (ρ : Equiv.Perm ι) (i : ι) (h : 0 < e i) :
    cycle e ρ (.inl i) = .inr ⟨i,h⟩ := by
  change Equiv.sumCongr ρ (Equiv.refl (High e)) (flipPos e (.inl i)) = _
  rw [flipPos,dite_eq_left h]
  rfl

lemma cycle_single (ρ : Equiv.Perm ι) (i : ι) (h : ¬ 0 < e i) :
    cycle e ρ (.inl i) = .inl (ρ i) := by
  change Equiv.sumCongr ρ (Equiv.refl (High e)) (flipPos e (.inl i)) = _
  rw [flipPos,dite_eq_right h]
  rfl

theorem connected [Fintype ι] {ρ : Equiv.Perm ι} (hρ : Connected ρ) (e : ι → ℕ) :
    Connected (cycle e ρ) := by
  intro S hn hs
  by_contra! h
  let T := univ.filter fun i => (.inl i : Places e) ∈ S
  have ht (i : ι) : i ∈ T ↔ (.inl i : Places e) ∈ S := by simp [T]
  have htne : T.Nonempty := by
    obtain ⟨i,hi⟩ := hn
    rcases i with i|j
    · exact ⟨i,(ht i).mpr hi⟩
    · exact ⟨ρ j.val,(ht _).mpr (h _ hi)⟩
  have hu : T = univ := by
    by_contra hu
    obtain ⟨i,hi,hni⟩ := hρ T htne hu
    apply hni
    apply (ht _).mpr
    have hh := h _ ((ht i).mp hi)
    by_cases he : 0 < e i
    · rw [cycle_pair ρ i he] at hh
      exact h _ hh
    · rwa [cycle_single ρ i he] at hh
  have hv (i : ι) : (.inl i : Places e) ∈ S := (ht i).mp (hu.symm ▸ mem_univ _)
  apply hs
  apply eq_univ_of_forall
  rintro (i|⟨i,hi⟩)
  · exact hv _
  · simpa only [cycle_pair ρ i hi] using h _ (hv i)

theorem carries (ρ : Equiv.Perm ι) (e : ι → ℕ) :
    Carries (cycle e ρ) (read p e) := by
  have hl (i : ι) : Low (read p e) (.inl i) :=
    fun y => ⟨low (y i),fun x => low_add (x i) (y i)⟩
  rintro (i|j)
  · by_cases hi : 0 < e i
    · rw [cycle_pair ρ i hi]
      right
      refine ⟨hl i,fun y => ?_⟩
      exact ⟨fun b => ↑((b.val+(y i).val)/p),fun x => high_add (x i) (y i) hi⟩
    · rw [cycle_single ρ i hi]
      exact .inl (hl _)
  · rw [cycle_high]
    exact .inl (hl _)

end LocalTransfer.Dyadic.Profile.Registers
