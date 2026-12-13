module
public import Mathlib.Data.Nat.Sqrt
public import TwoPrimeWindows.MarkedDigits

/-!
# Pooling phases from arbitrarily placed marks

A test at each selected position forces its phase into the lower
arc. A chain of positive sums then gives a single phase dominating
all the selected ones. The marks need not form a regular grid.
-/
@[expose] public section
namespace TwoPrimeWindows.Marked

open Finset TwoPrimeWindows.Returns LocalTransfer.Dyadic.Profile.Tree
noncomputable section
variable {s v i j p k n u d H t : ℕ} {M U A : Finset ℕ}

/-- For every marked word, failure of the tests forces the root to
lie in the lower arc and dominate the phase of each selected mark. -/
def Pools (s v : ℕ) (A U : Finset ℕ) (R : ℕ) :=
  ∀ k, Allowed s A k → (∀ u ∈ U, ¬Detects s (s^v) k u) →
    s*phase (s^v) k R < s^v ∧
      ∀ p ∈ A, phase (s^v) k (weight s v p) ≤ phase (s^v) k R

theorem pool (hs : 3 ≤ s) (ha : A ⊆ range v) :
    ∃ U : Finset ℕ, U.card ≤ 2*A.card ∧ ∃ R, Pools s v A U R := by
  have h₀ : 0 < s := by omega
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨∅,by simp,0,fun k _ _ => ⟨?_,by simp⟩⟩
    simpa [phase] using Nat.pow_pos (n:=v) h₀
  | @insert p A hp ih =>
    obtain ⟨U,hU,R,hr⟩ := ih ((subset_insert p A).trans ha)
    let z := weight s v p
    let w := R+(s-2)*z
    refine ⟨insert w (insert z U),?_,w,?_⟩
    · rw [card_insert_of_notMem hp]
      have h₁ := card_insert_le w (insert z U)
      have h₂ := card_insert_le z U
      omega
    intro k hk hmiss
    obtain ⟨hl,hdom⟩ := hr k (fun i hi => hk i (mem_insert_of_mem hi))
      (fun u hu => hmiss u (mem_insert_of_mem (mem_insert_of_mem hu)))
    have hz := unhit (hmiss z (mem_insert_of_mem (mem_insert_self ..)))
      (move_small hs ha (mem_insert_self ..) hk)
    obtain ⟨hw,h₁,h₂⟩ := merge hs hl hz (hmiss w (mem_insert_self ..))
    refine ⟨hw,?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact h₂
    exact (hdom _ hi).trans h₁

def thin (t : ℕ) (M : Finset ℕ) := M.filter fun p => ∀ q ∈ M, q/t = p/t → q ≤ p

lemma thin_sub (t : ℕ) (M : Finset ℕ) : thin t M ⊆ M := filter_subset ..

lemma thin_size {m : ℕ} (hm : M ⊆ range v) (hv : v ≤ t*m) :
    (thin t M).card ≤ m := by
  apply le_trans _ (card_range m).le
  apply card_le_card_of_injOn (fun p => p/t)
  · intro p hp
    exact mem_range.mpr (Nat.div_lt_of_lt_mul ((mem_range.mp (hm (thin_sub _ _ hp))).trans_le hv))
  intro p hp q hq he
  obtain ⟨hp,hl⟩ := mem_filter.mp hp
  obtain ⟨hq,hu⟩ := mem_filter.mp hq
  exact Nat.le_antisymm (hu p hp he) (hl q hq he.symm)

lemma thin_next (ht : 0 < t) (hq : j ∈ M) :
    ∃ p ∈ thin t M, j ≤ p ∧ p < j+t := by
  let A := M.filter fun i => i/t = j/t
  have hj : j ∈ A := mem_filter.mpr ⟨hq,rfl⟩
  let p := A.max' ⟨j,hj⟩
  have hp : p ∈ A := A.max'_mem _
  obtain ⟨hm,he⟩ := mem_filter.mp hp
  refine ⟨p,mem_filter.mpr ⟨hm,?_⟩,A.le_max' j hj,?_⟩
  · intro l hl he'
    exact A.le_max' l (mem_filter.mpr ⟨hl,he'.trans he⟩)
  have hi : p < t*(j/t+1) := by
    rw [mul_comm t,← Nat.div_lt_iff_lt_mul ht]
    omega
  rw [mul_add,mul_one] at hi
  exact hi.trans_le (Nat.add_le_add_right (Nat.mul_div_le j t) _)
/-- The second test includes the excluded right endpoint. -/
lemma reflects (hs : 3 ≤ s) (hn : 0 < n) (h : n ≤ s * phase n k u)
    (hd : n ∣ s*phase n k u) :
    Detects s n k u ∨ Detects s n k ((s-1)*u) := by
  by_cases hl : s*phase n k u < (s-1)*n
  · exact .inl ⟨h,hl⟩
  right
  have hu := phase_lt hn k u
  have he : s*phase n k u = (s-1)*n := by
    obtain ⟨a,ha⟩ := hd
    have hx : n*a < n*s := by
      rw [← ha,mul_comm n]
      exact Nat.mul_lt_mul_of_pos_left hu (by omega)
    have ha' := Nat.lt_of_mul_lt_mul_left hx
    rw [ha,mul_comm n]
    exact le_antisymm (Nat.mul_le_mul_right n (by omega)) (by rw [mul_comm a,← ha]; exact not_lt.mp hl)
  have hp : 0 < phase n k u := Nat.pos_of_ne_zero fun h0 => by rw [h0,mul_zero] at h; omega
  have hz : (s-1)*phase n k u = (n-phase n k u)+n*(s-2) := by
    have h₁ := congrArg (fun x => x*n) (show s-1=(s-2)+1 by omega)
    simp only [add_mul,one_mul] at h₁
    rw [Nat.sub_mul,one_mul,Nat.mul_comm n]
    omega
  rw [Detects,phase_mul,hz,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show n-phase n k u < n by omega)]
  have hy : s*(n-phase n k u) = n := by
    rw [Nat.mul_sub,he,Nat.sub_mul,one_mul]
    have := Nat.le_mul_of_pos_left n (by omega : 0 < s)
    omega
  rw [hy]
  exact ⟨le_rfl,lt_of_lt_of_le (show n < 2*n by omega) (Nat.mul_le_mul_right _ (by omega))⟩

lemma probe_pair (hs : 3 ≤ s) (hi : i < v)
    (hlo : s^i ∣ k) (hhi : ¬ s^(i+1) ∣ k) :
    Detects s (s^v) k (weight s v i) ∨ Detects s (s^v) k ((s-1)*weight s v i) := by
  have hp : 0 < s := by omega
  have h := digit_weight hp hlo hhi le_rfl hi (t:=1) (by omega)
  rw [pow_one] at h
  refine reflects hs (Nat.pow_pos hp) h ?_
  rw [moved hi,digit_normal hi]
  apply mul_dvd_mul_left
  apply mul_dvd_mul_left
  rw [Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow s (by omega)),
    Nat.mod_eq_zero_of_dvd hlo]

def tail (s H : ℕ) :=
  (range H).image (fun i => s^i) ∪ (range H).image (fun i => (s-1)*s^i)

lemma tail_bound (s H : ℕ) : (tail s H).card ≤ 2*H := by
  rw [two_mul]
  exact (card_union_le ..).trans
    (Nat.add_le_add (card_image_le.trans (card_range _).le) (card_image_le.trans (card_range _).le))

lemma tail_cover (hs : 3 ≤ s) (hi : i < v) (hh : v ≤ i+H)
    (hlo : s^i ∣ k) (hhi : ¬s^(i+1) ∣ k) :
    ∃ u ∈ tail s H, Detects s (s^v) k u := by
  have hm := mem_range.mpr (show v-1-i < H by omega)
  rcases probe_pair hs hi hlo hhi with ha|hb
  · exact ⟨_,mem_union_left _ (mem_image.mpr ⟨_,hm,rfl⟩),ha⟩
  exact ⟨_,mem_union_right _ (mem_image.mpr ⟨_,hm,rfl⟩),hb⟩

/-- A short list for every placement of the marks. The parameter t
trades off the number of selected marks and the number of doublings. -/
theorem grid {m l : ℕ} (hs : 3 ≤ s) (hm : M ⊆ range v) (hg : Spans v H M)
    (ht : 0 < t) (hv : v ≤ t*m) (hl : s^(H+t) ≤ 2^l) :
    ∃ V : Finset ℕ, V.card ≤ 2*m+l+2*H ∧ Covers s v M V := by
  obtain ⟨U,hu,R,hr⟩ := pool hs ((thin_sub t M).trans hm)
  refine ⟨(U ∪ doubles R l) ∪ tail s H,?_,?_⟩
  · have hc := card_union_le (U ∪ doubles R l) (tail s H)
    have hd := card_union_le U (doubles R l)
    have hd' : (doubles R l).card ≤ l := card_image_le.trans (card_range l).le
    have hn := thin_size hm hv
    have ht' := tail_bound s H
    omega
  intro k hk hv' ha
  obtain ⟨j,hj,h₀,h₁⟩ := first_digit hk hv'
  rcases lt_or_ge (j+H) v with h|h
  · by_contra! hmiss
    obtain ⟨i,hi,hi',hi''⟩ := hg j h
    obtain ⟨p,hp,hlp,hpp⟩ := thin_next ht hi
    have hpv := mem_range.mp (hm (thin_sub t M hp))
    have hy := digit_weight (by omega : 0 < s) h₀ h₁ (hi'.trans hlp)
      hpv (by omega : p < j+(H+t))
    obtain ⟨ht',hdom⟩ := hr k (fun q hq => ha q (thin_sub t M hq))
      (fun u hu' => hmiss u (mem_union_left _ (mem_union_left _ hu')))
    have hroot := double_bound (l:=l) hs ht'
      (fun u hu' => hmiss u (mem_union_left _ (mem_union_right _ hu')))
    exact hroot.not_ge (hy.trans (Nat.mul_le_mul hl (hdom _ hp)))
  obtain ⟨u,hu',hd⟩ := tail_cover hs hj h h₀ h₁
  exact ⟨u,mem_union_right _ hu',hd⟩

theorem upper (hs : 3 ≤ s) (hm : M ⊆ range v) (hg : Spans v H M) :
    ∃ V : Finset ℕ, V.card ≤ (2+Nat.clog 2 s)*(H+Nat.sqrt v+1) ∧ Covers s v M V := by
  let w := Nat.sqrt v+1
  have hl : s^(H+w) ≤ 2^(Nat.clog 2 s*(H+w)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) s) _
  obtain ⟨V,hv,hV⟩ := grid (m:=w) hs hm hg (show 0 < w by omega)
    (Nat.lt_succ_sqrt v).le hl
  exact ⟨V,hv.trans_eq (by unfold w; ring),hV⟩

end
end TwoPrimeWindows.Marked
