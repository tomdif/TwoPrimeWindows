module
public import TwoPrimeWindows.ReturnCarry
public import Mathlib.Data.Finset.Prod

/-!
# Readout intervals and their integer records

A record stores the position and the value of each nonzero carry.
Equality of records on the same set of edges also determines all
zero carries there.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section
variable {H b d j i a B : ℕ} {A I V : Finset ℕ}
  {S : Spectrum (Frequency d)} {x : ℕ → Fin d → ℝ} {k l : Frequency d}

def trim (H : ℕ) (I : Finset ℕ) :=
  I.filter fun j => ∀ i ∈ range (H+1), j+i ∈ I

@[simp] lemma mem_trim : j ∈ trim H I ↔ ∀ i ≤ H, j+i ∈ I := by
  simp only [trim,mem_filter,mem_range,Nat.lt_succ_iff]
  exact ⟨fun h => h.2, fun h => ⟨by simpa using h 0 (by omega),h⟩⟩

lemma trim_sub (H : ℕ) (I : Finset ℕ) : trim H I ⊆ I := filter_subset _ _

lemma trim_mono (H : ℕ) (h : A ⊆ I) : trim H A ⊆ trim H I := by
  intro j hj
  exact mem_trim.mpr fun i hi => h (mem_trim.mp hj i hi)

def edges (H : ℕ) (A : Finset ℕ) :=
  A.biUnion fun a => (range H).image fun i => a+i

lemma mem_edges : j ∈ edges H A ↔ ∃ a ∈ A, ∃ i < H, a+i=j := by
  simp [edges]

lemma edges_sub (h : A ⊆ trim H I) : edges H A ⊆ I := by
  intro j hj
  obtain ⟨a,ha,i,hi,rfl⟩ := mem_edges.mp hj
  exact mem_trim.mp (h ha) i hi.le

lemma edges_disjoint {T : Finset ℕ}
    (h : ∀ a ∈ A, ∀ b ∈ T, a+H < b ∨ b+H < a) :
    Disjoint (edges H A) (edges H T) := by
  rw [disjoint_left]
  intro j hj hj'
  obtain ⟨a,ha,i,hi,h₁⟩ := mem_edges.mp hj
  obtain ⟨b,hb,l,hl,h₂⟩ := mem_edges.mp hj'
  have h₃ := h _ ha _ hb
  omega

def letters (V : Finset ℕ) (b : ℕ) : Finset (ℕ × ℤ) :=
  V ×ˢ ((range (2*b+1)).image fun i : ℕ => (i:ℤ)-b)

lemma letters_size (V : Finset ℕ) (b : ℕ) : (letters V b).card ≤ V.card*(2*b+1) := by
  rw [letters,card_product]
  exact Nat.mul_le_mul_left _ (card_image_le.trans (card_range _).le)

lemma mem_letters {z : ℤ} (hj : j ∈ V) (hz : |z| ≤ (b:ℤ)) : (j,z) ∈ letters V b := by
  have he := abs_le.mp hz
  exact mem_product.mpr ⟨hj,mem_image.mpr
    ⟨(z+b).toNat,mem_range.mpr (by omega),by omega⟩⟩

namespace Orbit
variable (o : Orbit x b)

def entries (U : Finset ℕ) (k : Frequency d) : Finset (ℕ × ℤ) :=
  (U.filter fun j => o.carry k j ≠ 0).image fun j => (j,o.carry k j)

@[simp] lemma mem_entries {z : ℤ} : (j,z) ∈ o.entries I k ↔
    j ∈ I ∧ o.carry k j ≠ 0 ∧ o.carry k j=z := by
  simp [entries,and_assoc]

lemma entries_sub (h : I ⊆ V) (k : Frequency d) :
    o.entries I k ⊆ letters V b := by
  rintro ⟨j,z⟩ hj
  obtain ⟨hi,_,rfl⟩ := o.mem_entries.mp hj
  exact mem_letters (h hi) (o.carry_bound ..)

lemma entries_agree (h : o.entries I k = o.entries I l) (hj : j ∈ I) :
    o.carry k j = o.carry l j := by
  by_cases h₁ : o.carry k j = 0
  · by_contra hn
    have h₂ : o.carry l j ≠ 0 := fun he => hn (h₁.trans he.symm)
    have hx := (o.mem_entries (k:=l)).mpr ⟨hj,h₂,rfl⟩
    rw [← h] at hx
    exact (o.mem_entries.mp hx).2.1 h₁
  · have hx := (o.mem_entries (k:=k)).mpr ⟨hj,h₁,rfl⟩
    rw [h] at hx
    exact (o.mem_entries.mp hx).2.2.symm

theorem common_edges (h : o.entries (edges H A) k = o.entries (edges H A) l)
    (ha : a ∈ A) :
    circleDist (dot (k-l) (x a)) ≤ (1/2:ℝ)^H :=
  (dot_distance_sub ..).trans (o.common_carries fun i hi =>
    o.entries_agree h (mem_edges.mpr ⟨a,ha,i,hi,rfl⟩))

lemma entries_energy (h : Models S x B) (I : Finset ℕ) (k : Frequency d) :
    ((o.entries I k).card:ℝ) ≤ (b:ℝ)^2 * S.energy I k := by
  let J := I.filter fun j => o.carry k j ≠ 0
  have hc : (o.entries I k).card ≤ J.card := card_image_le
  have h₁ : (J.card:ℝ) ≤ (b:ℝ)^2 * S.energy J k := by
    unfold Spectrum.energy
    rw [mul_sum]
    have he := sum_le_sum (s:=J)
      (fun j hj => o.jump_energy (mem_filter.mp hj).2 h)
    simpa using he
  exact (show ((o.entries I k).card:ℝ) ≤ (J.card:ℝ) by exact_mod_cast hc).trans
    (h₁.trans (mul_le_mul_of_nonneg_left (S.energy_mono (filter_subset _ _) k)
      (sq_nonneg _)))

end Orbit
end
end TwoPrimeWindows.Returns
