module
public import TwoPrimeWindows.RegisterCancel

/-!
# Two finite counts

For any finite abelian group, the size of the kernel of multiplication
by p twice is the product of the sizes of the kernels on G and on pG.
-/
@[expose] public section
noncomputable section
namespace LocalTransfer.Dyadic.Profile.Registers

open Finset
open scoped Classical

variable {G : Type*} [AddCommGroup G]

/-- Number of elements killed by n. -/
def torsion (n : ℕ) (G : Type*) [AddCommGroup G] : ℕ :=
  Nat.card {x : G // n • x = 0}

theorem killed_top (p : ℕ) (G : Type*) [AddCommGroup G] :
    killed p (⊤ : AddSubgroup G) = torsion p G := by
  simp [killed,torsion]

lemma torsion_card (p : ℕ) (G : Type*) [AddCommGroup G] :
    torsion p G * Nat.card (multiples p G) = Nat.card G := by
  let f := nsmulAddMonoidHom (α := G) p
  change Nat.card f.ker * Nat.card f.range = Nat.card G
  rw [← AddSubgroup.index_ker f,AddSubgroup.card_mul_index]

private lemma multiple_card (p : ℕ) (G : Type*) [AddCommGroup G] :
    killed p (multiples p G) * Nat.card (multiples (p^2) G) =
      Nat.card (multiples p G) := by
  let M := multiples p G
  let f : M →+ G := (nsmulAddMonoidHom (α := G) p).comp M.subtype
  have hker : killed p M = Nat.card f.ker := by
    refine Nat.card_congr ⟨fun u => ⟨⟨u.val,u.property.1⟩,u.property.2⟩,
      fun v => ⟨v.val.val,v.val.property,v.property⟩,fun _ => rfl,fun _ => rfl⟩
  have hrg : multiples (p^2) G = f.range := by
    apply le_antisymm
    · rintro _ ⟨u,rfl⟩
      refine ⟨⟨p • u,u,rfl⟩,?_⟩
      change p • p • u = p^2 • u
      rw [sq,mul_smul]
    · rintro _ ⟨⟨_,⟨u,rfl⟩⟩,rfl⟩
      refine ⟨u,?_⟩
      change p^2 • u = p • p • u
      rw [sq,mul_smul]
  rw [hker,hrg,← AddSubgroup.index_ker f,AddSubgroup.card_mul_index]

theorem torsion_sq [Finite G] (p : ℕ) :
    torsion p G * killed p (multiples p G) = torsion (p^2) G := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := multiples (p^2) G))
  rw [mul_assoc, multiple_card,torsion_card,torsion_card]

end LocalTransfer.Dyadic.Profile.Registers
