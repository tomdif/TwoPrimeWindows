module
public import TwoPrimeWindows.ReturnExponent

/-!
# From weighted frequency bounds to one common distribution

The coordinates are sampled with probabilities proportional to their
energy, after sampling a high-energy mode with its damped weight.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns.Spectrum

open Finset
noncomputable section
variable {κ α : Type*} {I W : Finset ℕ} {t : ℕ} {M E : ℝ} {A : Finset α}
    (S : Spectrum κ)

def misses (I W : Finset ℕ) (E : ℝ) : Finset κ :=
  (S.high I E).filter fun k => 512*S.energy (I ∩ W) k ≤ S.energy I k

@[simp] lemma mem_misses {k : κ} : k ∈ S.misses I W E ↔
    k ∈ S.high I E ∧ 512*S.energy (I ∩ W) k ≤ S.energy I k := mem_filter

def allocation (I : Finset ℕ) (E : ℝ) (t j : ℕ) :=
  ∑ k ∈ S.high I E, (S.mass I t k / S.energy I k) * S.signal k j

lemma allocation_nonneg (I : Finset ℕ) (E : ℝ) (t j : ℕ) : 0 ≤ S.allocation I E t j :=
  sum_nonneg fun k hk => mul_nonneg (div_nonneg
    (S.mass_nonneg _ _ (S.mem_high.mp hk).1) (S.energy_nonneg I k)) (S.range ..).1

lemma allocation_on (I W : Finset ℕ) (E : ℝ) (t : ℕ) :
    ∑ j ∈ W, S.allocation I E t j =
      ∑ k ∈ S.high I E, (S.mass I t k / S.energy I k) * S.energy W k := by
  unfold allocation energy
  rw [sum_comm]
  simp only [mul_sum]

lemma allocation_sum (I : Finset ℕ) (t : ℕ) (he : 0 ≤ E) :
    ∑ j ∈ I, S.allocation I E t j = ∑ k ∈ S.high I E, S.mass I t k := by
  rw [S.allocation_on]
  apply sum_congr rfl
  intro k hk
  exact div_mul_cancel₀ _ (he.trans_lt (S.mem_high.mp hk).2).ne'

lemma allocation_covers (I W : Finset ℕ) (t : ℕ) (he : 0 ≤ E) :
    ∑ k ∈ S.high I E, S.mass I t k ≤
      (∑ k ∈ S.misses I W E, S.mass I t k) + 512 * ∑ j ∈ I ∩ W, S.allocation I E t j := by
  rw [S.allocation_on,misses,sum_filter,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro k hk
  have hm := S.mass_nonneg I t (S.mem_high.mp hk).1
  have hp := he.trans_lt (S.mem_high.mp hk).2
  have hu := S.energy_nonneg (I ∩ W) k
  split
  · exact le_add_of_nonneg_right (by positivity)
  · rename_i hn
    rw [zero_add]
    calc
      _ = S.mass I t k / S.energy I k * S.energy I k :=
        (div_mul_cancel₀ _ hp.ne').symm
      _ ≤ S.mass I t k / S.energy I k * (512 * S.energy (I ∩ W) k) :=
        mul_le_mul_of_nonneg_left (le_of_not_ge hn) (div_nonneg hm hp.le)
      _ = _ := by ring

/-- The same normalized allocation hits every eligible candidate. -/
theorem hits_of_misses {S : Spectrum κ} (N : α → Finset ℕ) (hm : 0 < M)
    (he : 0 ≤ E) (ht : Level S I M E t)
    (h : ∀ a ∈ A, ∑ k ∈ S.misses I (N a) E, S.mass I t k ≤ M/10) : Hits N I A := by
  let Z := ∑ k ∈ S.high I E, S.mass I t k
  have hb : M/5 ≤ Z := ht.abundant
  have hp : 0 < Z := by linarith
  refine ⟨fun j => S.allocation I E t j / Z,fun j _ =>
    div_nonneg (S.allocation_nonneg ..) hp.le,?_,?_⟩
  · rw [← sum_div,S.allocation_sum I t he]
    exact div_self hp.ne'
  · intro a ha
    rw [← sum_filter,show I.filter (fun i => i ∈ N a) = I ∩ N a by ext; simp,← sum_div]
    apply (le_div_iff₀ hp).mpr
    have hw : Z ≤ (∑ k ∈ S.misses I (N a) E, S.mass I t k) +
        512 * ∑ j ∈ I ∩ N a, S.allocation I E t j :=
      S.allocation_covers I (N a) t he
    linarith only [hw,h a ha,hb]

end
end TwoPrimeWindows.Returns.Spectrum
