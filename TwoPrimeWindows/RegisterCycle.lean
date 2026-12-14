module
public import TwoPrimeWindows.RegisterSums
public import TwoPrimeWindows.RegisterCarry

/-!
# The digit cycle with arbitrary tests on differences

The row at a position applies an integer-valued function to the
difference of the next digit and the current one. Proper counts factor.
If the product of the row sums on the alphabet is not a multiple of
the alphabet size, the full family varies.
-/
@[expose] public section
noncomputable section
namespace LocalTransfer.Dyadic.Profile.Registers.Cycle

open Finset
open scoped Classical

variable {ι A G : Type*} [Fintype ι] [AddCommGroup A] [Fintype A]
  [AddCommGroup G] [Fintype G] {ρ : Equiv.Perm ι} {d : ι → G → A} {m : ℤ}

def words (ρ : Equiv.Perm ι) (d : ι → G → A) (f : ι → A → ℤ) (i : ι) (x : G) : ℤ :=
  f i (d (ρ i) x - d i x)

omit [AddCommGroup A] [AddCommGroup G] in
theorem Uniform.size (hu : Uniform d m) :
    (Fintype.card G : ℤ) = m * (Fintype.card A : ℤ)^(Fintype.card ι) := by
  simpa using hu (fun _ => 1)

theorem factor (hρ : Connected ρ) (hd : Carries ρ d) (hu : Uniform d m)
    (f : ι → A → ℤ) {S : Finset ι} (hs : S ≠ univ) (a : ι → G) :
    (Fintype.card A : ℤ)^S.card * corrInt S (words ρ d f) a =
      (Fintype.card G : ℤ) * ∏ i ∈ S, ∑ u, f i u := by
  choose g hg _ using fun i => hd.change i (a (ρ i)-a i)
  let F := fun (i : ι) (u v : A) => f i (v - (g i u + u))
  have hk (i : ι) (u : A) : (∑ v, F i u v) = ∑ b, f i b := by
    apply Fintype.sum_equiv (Equiv.addRight (-(g i u+u)))
    intro b
    simp only [F,sub_eq_add_neg]
    rfl
  have hx (x : G) (i : ι) : words ρ d f i (x + a i) =
      F i (d i (x+a i)) (d (ρ i) (x+a (ρ i))) := by
    have he := hg i (x+a i)
    rw [add_assoc,add_sub_cancel] at he
    unfold F words
    rw [he]
    congr 1
    abel
  have hc : corrInt S (words ρ d f) a = m * count ρ S F := by
    unfold corrInt
    simp_rw [hx]
    exact hd.uniform hu a (fun y => ∏ j ∈ S, F j (y j) (y (ρ j)))
  rw [hc, mul_left_comm, proper hρ hk hs, hu.size,mul_assoc]

theorem proper_stable (hρ : Connected ρ) (hd : Carries ρ d) (hu : Uniform d m)
    (f : ι → A → ℤ) {S : Finset ι} (hs : S ≠ univ) :
    Stable S (words ρ d f) := by
  intro a b
  have hpos : (Fintype.card A : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  exact mul_left_cancel₀ (pow_ne_zero S.card hpos)
    ((factor hρ hd hu f hs a).trans (factor hρ hd hu f hs b).symm)

private lemma complete_average (hρ : Connected ρ) (hd : Carries ρ d) (hu : Uniform d m)
    (f : ι → A → ℤ) (i : ι) (hi : ({i} : Finset ι) ≠ univ)
    (h : Stable univ (words ρ d f)) :
    corrInt univ (words ρ d f) 0 = m * ∏ j, ∑ u, f j u := by
  let w := words ρ d f
  let r := fun j => ∑ u, f j u
  let q := (Fintype.card A : ℤ)
  let n := Fintype.card ι
  let N := (Fintype.card G : ℤ)
  have hn : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have h1 : q * (∑ y, w i y) = N * r i := by
    simpa [corrInt,w,N,q,r] using factor hρ hd hu f hi 0
  have he : univ.erase i ≠ univ := fun he => notMem_erase i univ (he.symm ▸ mem_univ _)
  have h2 : q^(univ.erase i).card * corrInt (univ.erase i) w 0 =
      N * ∏ j ∈ univ.erase i, r j := factor hρ hd hu f he 0
  have h3 : q^n = q * q^(univ.erase i).card := by
    rw [← pow_succ',card_erase_add_one (mem_univ i),card_univ]
  have h4 : N * corrInt univ w 0 = (∑ y, w i y) * corrInt (univ.erase i) w 0 :=
    h.erase (mem_univ i) 0
  have ha : q^n * corrInt univ w 0 = N * ∏ j, r j := by
    apply mul_left_cancel₀ hn
    calc
      _ = q^n * (N * corrInt univ w 0) := by ring
      _ = (q * ∑ y, w i y) * (q^(univ.erase i).card * corrInt (univ.erase i) w 0) := by
        rw [h4,h3]
        ring
      _ = _ := by rw [h1,h2,← mul_prod_erase univ r (mem_univ i)]; ring
  apply mul_left_cancel₀ (pow_ne_zero n hq)
  change q^n * corrInt univ w 0 = q^n * (m * ∏ j, r j)
  rw [ha,show N = m * q^n from hu.size]
  ring

/-- Nondivisibility forces a varying full count. The alphabet tests may
have different weights and different shapes at different positions. -/
theorem first (hρ : Connected ρ) (hd : Carries ρ d) (hu : Uniform d m)
    (f : ι → A → ℤ) (i : ι) (hi : ({i} : Finset ι) ≠ univ)
    (hdiv : ¬ (Fintype.card A : ℤ) ∣ ∏ j, ∑ u, f j u) :
    ¬ Stable univ (words ρ d f) ∧ ∀ S ⊂ univ, Stable S (words ρ d f) := by
  refine ⟨?_,fun _ hs => proper_stable hρ hd hu f hs.ne⟩
  intro h
  have he : corrInt univ (words ρ d f) 0 = m * count ρ univ (fun j u v => f j (v-u)) := by
    simp only [corrInt,words,Pi.zero_apply,add_zero]
    exact hu (fun y => ∏ j, f j (y (ρ j)-y j))
  have hm : m ≠ 0 := by
    have hn : (Fintype.card G : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    rw [hu.size] at hn
    exact left_ne_zero_of_mul hn
  rw [complete_average hρ hd hu f i hi h] at he
  exact hdiv (by rw [mul_left_cancel₀ hm he]; exact diagonal ρ i f)

end LocalTransfer.Dyadic.Profile.Registers.Cycle
