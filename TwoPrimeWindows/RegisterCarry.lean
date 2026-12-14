module
public import TwoPrimeWindows.RegisterPaths
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Choose

/-!
# Carrying between consecutive digits

The next digit under translation can depend on the current one.
If it does, the current digit itself must translate by a constant.
The new coordinate at each vertex uses the shift of its outgoing row.
All those coordinates remain uniformly distributed together.
-/
@[expose] public section
noncomputable section
namespace LocalTransfer.Dyadic.Profile.Registers.Cycle

open Finset
open scoped Classical

variable {ι A G : Type*} [Fintype ι] [AddCommGroup A] [Fintype A]
  [AddCommGroup G] [Fintype G] {ρ : Equiv.Perm ι} {d : ι → G → A} {m : ℤ}

def Uniform (d : ι → G → A) (m : ℤ) : Prop :=
  ∀ f : (ι → A) → ℤ, (∑ x, f (fun i => d i x)) = m * ∑ y, f y

def Low (d : ι → G → A) (i : ι) : Prop :=
  ∀ h : G, ∃ a : A, ∀ x : G, d i (x+h) = d i x + a

def Carries (ρ : Equiv.Perm ι) (d : ι → G → A) : Prop :=
  ∀ i, Low d (ρ i) ∨ (Low d i ∧
    ∀ h : G, ∃ f : A → A, ∀ x, d (ρ i) (x+h) = d (ρ i) x + f (d i x))

omit [Fintype ι] [Fintype A] [Fintype G] in
theorem Carries.change (h : Carries ρ d) (i : ι) (a : G) :
    ∃ f : A → A, (∀ x, d (ρ i) (x+a) = d (ρ i) x + f (d i x)) ∧
      (Low d (ρ i) → ∀ u v, f u = f v) := by
  by_cases hl : Low d (ρ i)
  · obtain ⟨b,hb⟩ := hl a
    exact ⟨fun _ => b,hb,fun _ _ _ => rfl⟩
  · obtain ⟨f,hf⟩ := ((h i).resolve_left hl).2 a
    exact ⟨f,hf,fun he => (hl he).elim⟩

theorem Carries.uniform (h : Carries ρ d) (hu : Uniform d m) (a : ι → G) :
    Uniform (fun i x => d i (x+a i)) m := by
  choose g hg hg' using fun i => h.change i (a (ρ i))
  let F : (ι → A) → (ι → A) :=
    fun y j => y j + g (ρ.symm j) (y (ρ.symm j))
  have hi : Function.Injective F := by
    intro y z he
    have ht (i : ι) (hl : Low d i) : y i = z i := by
      have hh := congrFun he i
      simp only [F] at hh
      rw [hg' (ρ.symm i) (by simpa) (y (ρ.symm i)) (z (ρ.symm i))] at hh
      exact add_right_cancel hh
    funext j
    rcases ρ.surjective j with ⟨i,rfl⟩
    rcases h i with hl|⟨hl,_⟩
    · exact ht _ hl
    · have hh := congrFun he (ρ i)
      simp only [F,Equiv.symm_apply_apply,ht i hl] at hh
      exact add_right_cancel hh
  have he (x : G) : (fun i => d i (x+a i)) = F (fun i => d i x) := by
    funext i
    rcases ρ.surjective i with ⟨j,rfl⟩
    simpa only [F,Equiv.symm_apply_apply] using hg j x
  intro f
  have hh : (∑ y, f (F y)) = ∑ y, f y :=
    Fintype.sum_equiv (Equiv.ofBijective F (Finite.injective_iff_bijective.mp hi)) _ _
      fun _ => rfl
  simp_rw [he]
  exact (hu (fun y => f (F y))).trans (congrArg (m * ·) hh)

end LocalTransfer.Dyadic.Profile.Registers.Cycle
