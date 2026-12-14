module
public import TwoPrimeWindows.RegisterExample

/-!
# Removing the common translation in the elementary case

Start with a cycle on d+1 digits. All its words are invariant under
translation of every digit by the same amount. Subtract a reference
digit to obtain d+1 tests on a group with only d coordinates.
-/
@[expose] public section
noncomputable section
namespace LocalTransfer.Dyadic.Profile.Registers

open Finset
open scoped Classical

open LocalTransfer.Dyadic.Profile.Registers.Cycle

variable {ι G H : Type*} [Fintype ι] [AddCommGroup G] [Fintype G]
  [AddCommGroup H] [Fintype H] {p : ℕ} {k : ι → ℕ}

/-- Transfer an example to a quotient when all rows factor through it. -/
theorem descend (π : H →+ G) (hp : Function.Surjective π) {m : ℤ}
    (hm : ∀ F : G → ℤ, (∑ x, F (π x)) = m * ∑ y, F y)
    {v : ι → H → ℤ} {w : ι → G → ℤ}
    (hv : Example p k v) (he : ∀ i x, v i x = w i (π x)) :
    Example p k w := by
  have hc : (Fintype.card H : ℤ) = m * (Fintype.card G : ℤ) :=
    by simpa using hm (fun _ => 1)
  have h0 : m ≠ 0 := by
    apply left_ne_zero_of_mul
    exact hc ▸ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  have ht (S : Finset ι) (a : ι → H) :
      corrInt S v a = m * corrInt S w (fun i => π (a i)) := by
    simp only [corrInt,he,map_add]
    exact hm (fun y => ∏ i ∈ S, w i (y+π (a i)))
  constructor
  · intro i y
    obtain ⟨x,rfl⟩ := hp y
    rw [← he]
    exact hv.binary i x
  · intro h
    apply hv.varies
    intro a b
    rw [ht,ht,h (fun i => π (a i)) (fun i => π (b i))]
  · intro S hs a
    choose b hb using fun i => hp (a i)
    have hh := hv.exact_count S hs b
    rw [ht,show (fun i => π (b i)) = a from funext hb,
      hc,mul_left_comm _ m,mul_assoc m] at hh
    exact mul_left_cancel₀ h0 hh

namespace Reference

variable {A : Type*} [AddCommGroup A]

def project (ι A : Type*) [AddCommGroup A] :
    (Option ι → A) →+ (ι → A) where
  toFun x i := x (some i) - x none
  map_zero' := by ext; simp
  map_add' x y := by ext; simp; abel

def addBase (x : ι → A) (b : A) : Option ι → A
  | none => b
  | some i => x i + b

theorem onto (ι A : Type*) [AddCommGroup A] :
    Function.Surjective (project ι A) := by
  exact fun x => ⟨addBase x 0,funext fun i => by simp [project,addBase]⟩

def equiv (ι A : Type*) [AddCommGroup A] :
    (Option ι → A) ≃ (ι → A) × A where
  toFun x := (project ι A x,x none)
  invFun y := addBase y.1 y.2
  left_inv x := by funext i; cases i <;> simp [project,addBase]
  right_inv y := by
    apply Prod.ext
    · funext i
      simp [project,addBase]
    · rfl

theorem uniform [Fintype A] (F : (ι → A) → ℤ) :
    (∑ x, F (project ι A x)) = (Fintype.card A : ℤ) * ∑ y, F y := by
  calc
    _ = ∑ w : (ι → A) × A, F w.1 :=
      Fintype.sum_equiv (equiv ι A) _ _ fun _ => rfl
    _ = _ := by simp [Fintype.sum_prod_type,mul_sum]

def digit (i : Option ι) (x : ι → A) : A := addBase x 0 i

omit [Fintype ι] in
lemma difference (i : Option ι) (x : Option ι → A) :
    digit i (project ι A x) = x i - x none := by
  cases i <;> simp [digit,project,addBase]

end Reference

theorem elementary [Nonempty ι] [NeZero p] (hp : p.Prime) {K : Option ι → ℕ}
    (hk : ∀ i, 0 < K i ∧ K i < p) :
    ∃ w : Option ι → (ι → ZMod p) → ℤ, Example p K w := by
  obtain ⟨ρ,hρ⟩ := exists_cycle (Option ι)
  have hi : 2 ≤ Fintype.card (Option ι) := by
    rw [Fintype.card_option]
    have := Fintype.card_pos (α := ι)
    omega
  let d := fun i (x : Option ι → ZMod p) => x i
  have hc : Carries ρ d := fun i => .inl fun a => ⟨a (ρ i),fun x => rfl⟩
  obtain ⟨f,hf⟩ := realize hp hi hk hρ hc (fun x => ⟨x,rfl⟩)
  refine ⟨words ρ Reference.digit f, descend (Reference.project ι (ZMod p))
    (Reference.onto _ _) Reference.uniform hf ?_⟩
  intro i x
  simp [words,Reference.difference,d]

end LocalTransfer.Dyadic.Profile.Registers
