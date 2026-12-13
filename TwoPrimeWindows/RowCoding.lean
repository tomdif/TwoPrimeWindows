module
public import TwoPrimeWindows.Branching

/-!
# Varying row widths and spacings

A path records one nonzero centered representative at each row end.
All such paths, starting at a prescribed representative, correspond
bijectively to streams of independent symbols. Each path lifts to one
compatible system at all integer moduli. Uniqueness is on the specified
row moduli only.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Rows

structure Layout where
  s : ℕ
  N : ℕ → ℕ
  C : ℕ → ℕ
  R : ℕ → ℕ
  hs : 2 ≤ s
  hn : ∀ j, 0 < N j
  hc : ∀ j, 0 < C j
  hr : ∀ j, 0 < R j
  step : ∀ j, N (j+1) = R j * N j
  nested : ∀ j, C j * N j ∣ C (j+1) * N (j+1)

namespace Layout
variable (D : Layout)

abbrev State (j : ℕ) := {a : ℤ // small D.s (D.N j) a ∧ a ≠ 0}
abbrev Alphabet (j : ℕ) := Fin (degree D.s (D.C j) (D.R j))
abbrev Stream := ∀ j : ℕ, D.Alphabet j
def Link (j : ℕ) (a : D.State j) (b : D.State (j+1)) :=
  (↑(D.C j*D.N j):ℤ) ∣ b.val-a.val
abbrev Paths (a : D.State 0) :=
  {p : (j : ℕ) → D.State j // p 0 = a ∧ ∀ j, D.Link j (p j) (p (j+1))}

theorem spos : 0 < D.s := lt_of_lt_of_le (by decide) D.hs

noncomputable def transition (j : ℕ) (a : D.State j) :
    D.Alphabet j ≃ {b : D.State (j+1) // D.Link j a b} := by
  let e := branchEquiv D.spos (D.hc j) (D.hr j) a.property.1 a.property.2
  refine e.trans ?_
  refine {
    toFun := fun b => ⟨⟨b.val, ?_, children_nonzero D.spos (D.hc j)
      a.property.1 a.property.2 b⟩, b.property.1⟩
    invFun := fun b => ⟨b.val.val,b.property,?_⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
  }
  · rw [D.step]
    exact b.property.2
  · rw [← D.step]
    exact b.val.property.1

variable (a : D.State 0)

noncomputable def walk (u : D.Stream) : (j : ℕ) → D.State j
  | 0 => a
  | j+1 => (D.transition j (walk u j) (u j)).val

noncomputable def encode (u : D.Stream) : D.Paths a :=
  ⟨D.walk a u, by rw [walk], by
    intro j
    rw [walk]
    exact (D.transition j (D.walk a u j) (u j)).property⟩

noncomputable def decode (p : D.Paths a) : D.Stream :=
  fun j => (D.transition j (p.val j)).symm ⟨p.val (j+1),p.property.2 j⟩

/-- A true bijection, including arbitrary variations in the number of choices. -/
noncomputable def coding : D.Stream ≃ D.Paths a where
  toFun := D.encode a
  invFun := D.decode a
  left_inv u := by
    funext j
    exact (D.transition j (D.walk a u j)).symm_apply_apply (u j)
  right_inv p := by
    apply Subtype.ext
    funext j
    change D.walk a (D.decode a p) j = p.val j
    induction j with
    | zero => rw [walk,p.property.1]
    | succ j ih =>
      rw [walk,ih]
      unfold decode
      rw [Equiv.apply_symm_apply]

def realizes (x : Profile) (p : D.Paths a) :=
  ∀ j, x.represents (D.C j * D.N j) (p.val j).val

theorem realization (p : D.Paths a) : ∃ x : Profile, D.realizes a x p :=
  residue_chain (q := fun j => D.C j * D.N j)
    (fun j => mul_pos (D.hc j) (D.hn j)) D.nested
    (v := fun j => (p.val j).val) p.property.2

lemma short (j : ℕ) (b : D.State j) : 2*b.val.natAbs < D.C j * D.N j := by
  have h := b.property.1
  have hm : ((D.s:ℤ)*b.val).natAbs = D.s*b.val.natAbs := by simp [Int.natAbs_mul]
  have hq := Nat.mul_le_mul_right b.val.natAbs D.hs
  have hu := Nat.le_mul_of_pos_left (D.N j) (D.hc j)
  unfold small at h
  omega

theorem unique_path {x : Profile} {p q : D.Paths a}
    (hp : D.realizes a x p) (hq : D.realizes a x q) : p=q := by
  apply Subtype.ext
  funext j
  apply Subtype.ext
  have hm := mul_pos (D.hc j) (D.hn j)
  exact short_equal (hp j) (hq j) hm hm (dvd_refl _) (by
    have := D.short j (p.val j)
    have := D.short j (q.val j)
    omega)

/-- Every stream can be read from its row residues alone. -/
theorem independent_symbols (u : D.Stream) :
    ∃ x : Profile, ∀ v : D.Stream, D.realizes a x (D.coding a v) ↔ v = u := by
  obtain ⟨x,hx⟩ := D.realization a (D.coding a u)
  refine ⟨x, fun v => ⟨fun h => ?_, fun h => h.symm ▸ hx⟩⟩
  exact (D.coding a).injective (D.unique_path a h hx)

#print axioms coding
#print axioms independent_symbols
end Layout
end LocalTransfer.Dyadic.Profile.Rows
