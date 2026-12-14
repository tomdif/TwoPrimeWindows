module
public import TwoPrimeWindows.RegisterCarry

/-!
# Uniform digit counts by translation of fibers

When the digits cover their target and obey the carry condition,
all fibers have the same size. This also handles higher unused digits.
-/
@[expose] public section
noncomputable section
namespace LocalTransfer.Dyadic.Profile.Registers.Cycle

open Finset
open scoped Classical

variable {ι A G : Type*} [Fintype ι] [AddCommGroup A] [Fintype A]
  [AddCommGroup G] [Fintype G] {ρ : Equiv.Perm ι} {d : ι → G → A}

omit [Fintype ι] [Fintype A] [Fintype G] in
lemma Carries.move (hc : Carries ρ d) {x y : G} (a : G) :
    (fun i => d i (x+a)) = (fun i => d i (y+a)) ↔
      (fun i => d i x) = (fun i => d i y) := by
  have h (u v t : G) (he : (fun i => d i u) = (fun i => d i v)) :
      (fun i => d i (u+t)) = (fun i => d i (v+t)) := by
    funext i
    rcases ρ.surjective i with ⟨j,rfl⟩
    obtain ⟨f,hf,_⟩ := hc.change j t
    have he' (t : ι) : d t u = d t v := congrFun he t
    rw [hf,hf,he',he']
  exact ⟨fun he => by simpa using h (x+a) (y+a) (-a) he, h x y a⟩

theorem Carries.of_onto (hc : Carries ρ d)
    (ha : Function.Surjective (fun x i => d i x)) : ∃ m, Uniform d m := by
  let D := fun x i => d i x
  let c := fun v : ι → A => ∑ x, if D x = v then (1:ℤ) else 0
  have he (y : ι → A) : c y = c (D 0) := by
    obtain ⟨x,rfl⟩ := ha y
    symm
    apply Fintype.sum_equiv (Equiv.addRight x)
    intro z
    have ht : D (z+x) = D x ↔ D z = D 0 := by simpa [D] using hc.move (x:=z) (y:=0) x
    change (if D z = D 0 then _ else _) = (if D (z+x) = D x then _ else _)
    simp only [ht]
  refine ⟨c (D 0),fun f => ?_⟩
  calc
    _ = ∑ x, ∑ y : ι → A, (if D x = y then (1:ℤ) else 0) * f y := by
      apply sum_congr rfl
      intro x _
      simp [D]
    _ = ∑ y, c y * f y := by rw [sum_comm]; simp only [c,sum_mul]
    _ = _ := by rw [mul_sum]; exact sum_congr rfl fun y _ => by rw [he y]

end LocalTransfer.Dyadic.Profile.Registers.Cycle
