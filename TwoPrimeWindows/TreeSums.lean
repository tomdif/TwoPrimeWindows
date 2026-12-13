module
public import TwoPrimeWindows.TreeGrid

/-!
# Binary trees of weighted sums

A parent is the left child plus (s-2) times the right child. As long
as tests miss, the sums cannot reach the upper endpoint or wrap.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Tree
open Finset

def weight (s B : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => weight s B j * (1+(s-2)*B^(2^j))

/-- All nodes including the leaves and root. The parameter R includes
the factor B^i locating the leftmost leaf of this subtree. -/
def nodes (s B R : ℕ) : ℕ → Finset ℕ
  | 0 => {R}
  | j+1 => insert (R*weight s B (j+1))
      (nodes s B R j ∪ nodes s B (R*B^(2^j)) j)

variable {s B k n j R x y : ℕ}

theorem node_bound (s B R j : ℕ) : (nodes s B R j).card+1 ≤ 2*2^j := by
  induction j generalizing R with
  | zero => simp [nodes]
  | succ j ih =>
    have hl := ih R
    have hr := ih (R*B^(2^j))
    rw [nodes,pow_succ]
    have hu := card_union_le (nodes s B R j) (nodes s B (R*B^(2^j)) j)
    have hi := card_insert_le (R*weight s B (j+1))
      (nodes s B R j ∪ nodes s B (R*B^(2^j)) j)
    omega

lemma merge (hs : 3 ≤ s)
    (hl : s*phase n k x < n) (hr : s*phase n k y < n)
    (h : ¬Detects s n k (x+(s-2)*y)) :
    s*phase n k (x+(s-2)*y) < n ∧
    phase n k x ≤ phase n k (x+(s-2)*y) ∧
    phase n k y ≤ phase n k (x+(s-2)*y) := by
  let a := phase n k x
  let b := phase n k y
  have hbd : s*(a+(s-2)*b) < (s-1)*n := by
    calc
      _ = s*a + (s-2)*(s*b) := by ring
      _ < n + (s-2)*n := Nat.add_lt_add_of_lt_of_le hl
        (Nat.mul_le_mul_left _ hr.le)
      _ = (s-1)*n := by rw [Nat.add_comm n,← Nat.succ_mul,show (s-2).succ=s-1 by omega]
  have hu : a+(s-2)*b < n := by
    apply Nat.lt_of_mul_lt_mul_left
    exact hbd.trans_le (Nat.mul_le_mul_right n (Nat.sub_le s 1))
  have he : phase n k (x+(s-2)*y) = a+(s-2)*b := by
    have hh : (s-2)*b < n := by omega
    rw [phase_add,phase_mul,Nat.mod_eq_of_lt hh,Nat.mod_eq_of_lt hu]
  refine ⟨unhit h (by rw [he]; exact hbd),?_,?_⟩
  · rw [he]
    exact Nat.le_add_right _ _
  · rw [he]
    exact (Nat.le_mul_of_pos_left _ (by omega : 0 < s-2)).trans (Nat.le_add_left _ _)

/-- The root stays in the lower arc and dominates each leaf. -/
theorem root_bound (hs : 3 ≤ s)
    (h : ∀ u ∈ nodes s B R j, ¬Detects s n k u)
    (hl : ∀ i < 2^j, s*phase n k (R*B^i) < (s-1)*n) :
    s*phase n k (R*weight s B j) < n ∧
    ∀ i < 2^j, phase n k (R*B^i) ≤ phase n k (R*weight s B j) := by
  induction j generalizing R with
  | zero =>
    have ht := hl 0 (by simp)
    simp only [pow_zero,mul_one] at ht
    have he := unhit (h R (by simp [nodes])) ht
    simp [weight,he]
  | succ j ih =>
    rw [nodes] at h
    rw [pow_succ] at hl ⊢
    have h₁ := ih (R:=R)
      (fun u hu => h u (mem_insert_of_mem (mem_union_left _ hu)))
      (fun i hi => hl i (by omega))
    have h₂ := ih (R:=R*B^(2^j))
      (fun u hu => h u (mem_insert_of_mem (mem_union_right _ hu)))
      (fun i hi => by
        rw [Nat.mul_assoc,← pow_add]
        exact hl _ (by omega))
    have he : R*weight s B (j+1) =
        R*weight s B j+(s-2)*(R*B^(2^j)*weight s B j) := by rw [weight]; ring
    have hu := h _ (mem_insert_self ..)
    rw [he] at hu ⊢
    obtain ⟨ht,ha,hb⟩ := merge hs h₁.1 h₂.1 hu
    refine ⟨ht,fun i hi => ?_⟩
    rcases lt_or_ge i (2^j) with hlt|hge
    · exact (h₁.2 i hlt).trans ha
    · have hx := h₂.2 (i-2^j) (by omega)
      rw [Nat.mul_assoc,← pow_add,Nat.add_sub_of_le hge] at hx
      exact hx.trans hb

/-- Doublings of the root, excluding the root itself. -/
def doubles (u l : ℕ) := (range l).image fun i : ℕ => 2^(i+1)*u

def probes (s B R j l : ℕ) :=
  nodes s B R j ∪ doubles (R*weight s B j) l

lemma probe_bound (s B R j l : ℕ) :
    (probes s B R j l).card+1 ≤ 2*2^j+l := by
  have h₁ := node_bound s B R j
  have h₂ : (doubles (R*weight s B j) l).card ≤ l :=
    card_image_le.trans (card_range _).le
  unfold probes
  have h₃ := card_union_le (nodes s B R j) (doubles (R*weight s B j) l)
  omega

variable {u l : ℕ}

lemma double_bound (hs : 3 ≤ s) (hu : s*phase n k u < n)
    (h : ∀ w ∈ doubles u l, ¬Detects s n k w) :
    2^l*phase n k u < n := by
  have hs' : 0 < s := by omega
  have step (i : ℕ) (hi : i ≤ l) :
      phase n k (2^i*u) = 2^i*phase n k u ∧ s*(2^i*phase n k u) < n := by
    induction i with
    | zero => simp [hu]
    | succ i ih =>
      obtain ⟨he,ht⟩ := ih (by omega)
      have hn := h _ (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)
      have hlt : 2*(2^i*phase n k u) < n :=
        (Nat.mul_le_mul_right _ (by omega : 2 ≤ s)).trans_lt ht
      have hbd : s*(2*(2^i*phase n k u)) < (s-1)*n := by
        rw [Nat.mul_left_comm]
        exact (Nat.mul_lt_mul_of_pos_left ht (by decide : 0 < 2)).trans_le
          (Nat.mul_le_mul_right _ (by omega))
      rw [pow_succ',Nat.mul_assoc] at hn ⊢
      rw [Nat.mul_assoc]
      have he' : phase n k (2*(2^i*u)) = 2*(2^i*phase n k u) := by
        rw [phase_mul,he,Nat.mod_eq_of_lt hlt]
      exact ⟨he',by simpa only [he'] using unhit hn (by rw [he']; exact hbd)⟩
  exact (Nat.le_mul_of_pos_left _ hs').trans_lt (step l le_rfl).2

lemma vanish {m : ℕ} (hb : 0 < B) (he : B^m = n)
    (hx : ∀ i < m, B*phase n k (u*B^i) < n) : phase n k u = 0 := by
  have chain (i : ℕ) (hi : i ≤ m) : phase n k (u*B^i) = B^i*phase n k u := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',← Nat.mul_assoc, Nat.mul_comm u B, Nat.mul_assoc,phase_mul,
        Nat.mod_eq_of_lt (hx i hi),ih (by omega),Nat.mul_assoc]
  have e := chain m le_rfl
  rw [he] at e
  have hy : phase n k (u*n) = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  rw [hy] at e
  have hn : 0 < n := he ▸ Nat.pow_pos hb
  exact (mul_eq_zero.mp e.symm).resolve_left hn.ne'

end LocalTransfer.Dyadic.Profile.Tree
