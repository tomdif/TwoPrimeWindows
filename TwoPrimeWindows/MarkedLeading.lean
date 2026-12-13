module
public import TwoPrimeWindows.MarkedUpper
public import TwoPrimeWindows.MarkedUniform
public import TwoPrimeWindows.MarkedLower

/-!
# The two leading terms for marked covers

A real coordinate may use a grid one digit longer, with a leading zero.
On the prescribed grid the top free digits require a separate list.
-/
@[expose] public section
namespace TwoPrimeWindows.Marked

open Finset TwoPrimeWindows.Returns LocalTransfer.Dyadic.Profile.Tree
noncomputable section
variable {s v i j p k n u d H t : ℕ} {M U A : Finset ℕ}

variable {F G J m L : ℕ}

/-- From every position below F there is a mark at most G places
above it, possibly at that position itself. -/
def Ahead (F G : ℕ) (M : Finset ℕ) :=
  ∀ j < F, ∃ p ∈ M, j ≤ p ∧ p ≤ j+G

lemma insert_leading (h : Spans v H M) : Ahead (v+1) H (insert v M) := by
  intro j hj
  rcases lt_or_ge (j+H) v with hl|hl
  · obtain ⟨p,hp,hi,hh⟩ := h j hl
    exact ⟨p,mem_insert_of_mem hp,hi,hh⟩
  exact ⟨v,mem_insert_self ..,by omega,hl⟩

lemma Tiny.small_side (hs : 3 ≤ s) (hn : 0 < n) (h : Tiny s n L k)
    (hl : s*(k%n) < n) : s^L*(k%n) < n := by
  rcases h.dichotomy hn with he|he
  · exact he
  have : 2*(k%n) < n := (Nat.mul_le_mul_right (k%n) (by omega : 2 ≤ s)).trans_lt hl
  exact (Nat.mul_le_mul_left _ (by omega : k%n ≤ n-k%n)).trans_lt he

/-- Separate probes for the root of the positive sum and the top
unrestricted digits. F counts positions up to the last mark. -/
theorem two_lists (hs : 3 ≤ s) (hm : M ⊆ range F) (ha : Ahead F G M)
    (ht : 0 < t) (hc : (thin t M).card ≤ m) (J : ℕ) :
    ∃ V : Finset ℕ, V.card ≤ 2*m+cost s (G+t)+cost s J ∧ Covers s (F+J) M V := by
  let n := s^(F+J)
  have h₀ : 0 < s := by omega
  have hn : 0 < n := Nat.pow_pos h₀
  obtain ⟨U,hU,R,hr⟩ := pool (v:=F+J) hs
    ((thin_sub t M).trans (hm.trans (range_mono (by omega))))
  obtain ⟨W,hW,hw⟩ := slim hs hn (G+t)
  obtain ⟨T,hT,hy⟩ := slim hs hn J
  let V := W.image (fun u => R*u)
  refine ⟨(U ∪ V) ∪ T,?_,?_⟩
  · have hv : V.card ≤ cost s (G+t) := card_image_le.trans hW
    have := card_union_le (U ∪ V) T
    have := card_union_le U V
    omega
  intro k hk hv hk'
  by_contra! hmiss
  obtain ⟨j,hj,h₁,h₂⟩ := first_digit hk hv
  rcases lt_or_ge j F with hl|hl
  · obtain ⟨q,hq,hlq,huq⟩ := ha j hl
    obtain ⟨p,hp,hqp,hpp⟩ := thin_next ht hq
    have hpv := mem_range.mp (hm (thin_sub t M hp))
    have hbound := digit_weight h₀ h₁ h₂ (hlq.trans hqp)
      (by omega : p < F+J) (by omega : p < j+(G+t))
    obtain ⟨ht',hdom⟩ := hr k (fun _ he => hk' _ (thin_sub _ _ he))
      (fun _ hu => hmiss _ (mem_union_left _ (mem_union_left _ hu)))
    have hz := hw (R*k) (fun u hu => by
      have he : phase n (R*k) u = phase n k (R*u) := by
        rw [phase,phase,← mul_assoc,mul_comm u R]
      rw [Detects,he]
      exact hmiss _ (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨u,hu,rfl⟩))))
    exact (hz.small_side hs hn ht').not_ge
      (hbound.trans (Nat.mul_le_mul_left _ (hdom p hp)))
  have hh := hy k (fun u hu => hmiss _ (mem_union_right _ hu))
  exact hk.ne' (hh.mul_vanish hs hv ((Nat.pow_dvd_pow s hl).trans h₁))

lemma add_zero_digit (hs : 3 ≤ s) (hv : k < s^v) (h : Allowed s M k) :
    Allowed s (insert v M) k := by
  intro p hp
  rcases mem_insert.mp hp with rfl|hp
  · exact (Nat.mod_le ..).trans_lt (hv.trans_le (Nat.le_mul_of_pos_left _ (by omega)))
  exact h p hp

/-- The new digit is zero for every input in the original problem.
The grid of the lifted cover is allowed for arbitrary real tests. -/
theorem extended (hs : 3 ≤ s) (hm : M ⊆ range v) (ha : Spans v H M)
    (ht : 0 < t) (hc : (thin t (insert v M)).card ≤ m) :
    ∃ d ≤ 2*m+cost s (H+t)+cost s 0, ∃ y : Fin d → ℝ, RealCover s v M y := by
  have hi : insert v M ⊆ range (v+1) := by
    apply insert_subset (mem_range.mpr (by omega))
    exact hm.trans (range_mono (by omega))
  obtain ⟨V,hV,h⟩ := two_lists hs hi (insert_leading ha) ht hc 0
  obtain ⟨y,hy⟩ := h.real hs
  refine ⟨V.card,hV,y,?_⟩
  intro k hk hu ha'
  exact hy k hk (hu.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
    (add_zero_digit hs hu ha')

theorem grid_upper (hs : 3 ≤ s) (hm : M ⊆ range F) (ha : Ahead F G M) (J : ℕ) :
    ∃ V : Finset ℕ, V.card ≤ 2*(Nat.sqrt F+1)+cost s (G+(Nat.sqrt F+1))+cost s J ∧
      Covers s (F+J) M V :=
  two_lists hs hm ha (Nat.succ_pos _) (thin_size hm (Nat.lt_succ_sqrt F).le) J

theorem real_upper (hs : 3 ≤ s) (hm : M ⊆ range v) (ha : Spans v H M) :
    ∃ d ≤ 2*(Nat.sqrt (v+1)+1)+cost s (H+(Nat.sqrt (v+1)+1))+cost s 0,
      ∃ y : Fin d → ℝ, RealCover s v M y := by
  have hi : insert v M ⊆ range (v+1) :=
    insert_subset (mem_range.mpr (by omega)) (hm.trans (range_mono (by omega)))
  exact extended hs hm ha (Nat.succ_pos _) (thin_size hi (Nat.lt_succ_sqrt (v+1)).le)

end
end TwoPrimeWindows.Marked
