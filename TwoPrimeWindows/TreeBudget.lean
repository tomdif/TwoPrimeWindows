module
public import TwoPrimeWindows.TreeExtension
public import Mathlib.Data.Finset.Max

/-!
# Counting tests inside a block

A separated list in (P,X] costs at most log base s of X/P plus one.
Everything is expressed using integer powers, including partial blocks.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Tree

open Finset

def queries (A : Finset ℕ) (X : ℕ) := (A.filter fun q => q ≤ X).card

def Budget (s P T c : ℕ) (A : Finset ℕ) :=
  ∀ X ≥ P, s^queries A X * P ≤ s^c * min T X

def Spaced (s : ℕ) (A : Finset ℕ) :=
  ∀ p ∈ A, ∀ q ∈ A, p < q → s*p ≤ q

variable {s P T F X Y c d : ℕ} {A B C : Finset ℕ}

lemma queries_le (A : Finset ℕ) (X : ℕ) : queries A X ≤ A.card :=
  card_filter_le ..

lemma queries_union (A B : Finset ℕ) (X : ℕ) :
    queries (A ∪ B) X ≤ queries A X + queries B X := by
  unfold queries
  rw [filter_union]
  exact card_union_le _ _

lemma Segment.append {R : ℕ} (hA : Segment F P T A) (hB : Segment F T R B) :
    Segment F P R (A ∪ B) := by
  refine ⟨hA.start,dvd_trans hA.span hB.span,mem_union_right _ hB.last,?_⟩
  intro q hq
  rcases mem_union.mp hq with h|h
  · obtain ⟨hp,ht,hf⟩ := hA.holds q h
    exact ⟨hp,dvd_trans ht hB.span,hf⟩
  · obtain ⟨hp,ht,hf⟩ := hB.holds q h
    exact ⟨hA.lt.trans hp,ht,hf⟩

lemma Segment.of_dvd {G : ℕ} (hA : Segment F P T A) (h : G ∣ F) : Segment G P T A := by
  refine ⟨hA.start,hA.span,hA.last,?_⟩
  intro q hq
  obtain ⟨h₁,h₂,h₃⟩ := hA.holds q hq
  exact ⟨h₁,h₂,dvd_trans h h₃⟩

lemma Budget.weaken (h : Budget s P T c A) (hs : 0 < s) (he : c ≤ d) :
    Budget s P T d A := fun X hx =>
  (h X hx).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hs he))

lemma Budget.of_card (hs : 0 < s) (ht : P ≤ T) (hc : A.card ≤ c) :
    Budget s P T c A := by
  intro X hx
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hs ((queries_le A X).trans hc))
    (le_min ht hx)

lemma Budget.extra (h : Budget s P T c A) (hs : 0 < s) (hc : B.card ≤ d) :
    Budget s P T (c+d) (A ∪ B) := by
  intro X hx
  have hle := (queries_union A B X).trans (Nat.add_le_add_left
    ((queries_le B X).trans hc) (queries A X))
  calc
    _ ≤ s^(queries A X+d)*P := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hs hle)
    _ = s^d*(s^queries A X*P) := by rw [pow_add]; ring
    _ ≤ s^d*(s^c*min T X) := Nat.mul_le_mul_left _ (h X hx)
    _ = _ := by rw [pow_add]; ring

lemma Budget.append {R : ℕ} (hA : Budget s P T c A) (hB : Budget s T R d B)
    (hs : 0 < s) (h : Segment F T R B) : Budget s P R (c+d) (A ∪ B) := by
  intro X hx
  have hu := Nat.mul_le_mul_right P (Nat.pow_le_pow_right hs (queries_union A B X))
  apply hu.trans
  rcases le_or_gt T X with ht|ht
  · have h₁ := hA X hx
    rw [min_eq_left ht] at h₁
    apply Nat.le_of_mul_le_mul_left _ h.start
    calc
      _ = (s^queries A X*P) * (s^queries B X*T) := by rw [pow_add]; ring
      _ ≤ s^c*T * (s^d*min R X) := Nat.mul_le_mul h₁ (hB X ht)
      _ = _ := by rw [pow_add]; ring
  · have he : queries B X = 0 := by
      unfold queries
      rw [card_eq_zero,filter_eq_empty_iff]
      exact fun q hq => not_le.mpr (ht.trans (h.holds q hq).1)
    rw [he,Nat.add_zero]
    exact (hA.weaken hs (Nat.le_add_right _ d) X hx).trans
      (Nat.mul_le_mul_left _ (min_le_min h.lt.le le_rfl))

theorem Spaced.count (ha : Spaced s A) (hp : P ≤ Y)
    (he : ∀ q ∈ A, P < q ∧ s*q ≤ Y) : s^A.card*P ≤ Y := by
  induction A using Finset.induction_on_max generalizing Y with
  | empty => simpa using hp
  | insert x A hx ih =>
    have hn : x ∉ A := fun e => (hx x e).false
    obtain ⟨h₁,h₂⟩ := he x (mem_insert_self ..)
    have hsub : A ⊆ insert x A := subset_insert _ _
    have ht := ih (fun y hy z hz => ha y (hsub hy) z (hsub hz))
      h₁.le (fun q hq => ⟨(he q (hsub hq)).1,
        ha q (hsub hq) x (mem_insert_self ..) (hx q hq)⟩)
    rw [card_insert_of_notMem hn,pow_succ',Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ ht).trans h₂

lemma Spaced.budget (h : Spaced s A) (hs : 0 < s) (ht : Segment F P T A) :
    Budget s P T 1 A := by
  intro X hx
  rw [pow_one]
  have he : Spaced s (A.filter fun q => q ≤ X) := fun p hp q hq =>
    h p (mem_filter.mp hp).1 q (mem_filter.mp hq).1
  apply he.count ((le_min ht.lt.le hx).trans (Nat.le_mul_of_pos_left _ hs))
  intro q hq
  obtain ⟨hq,hle⟩ := mem_filter.mp hq
  obtain ⟨hp,hd,_⟩ := ht.holds _ hq
  exact ⟨hp,Nat.mul_le_mul_left _ (le_min (Nat.le_of_dvd ht.pos hd) hle)⟩

lemma usable.entry (h : usable F P T A) {p : ℕ} (hp : p ∈ readings T A) :
    ∃ u ∈ A, T=u*p := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
  have hd := dvd_trans (dvd_mul_right u F) (h u hu).2.1
  exact ⟨u,hu,(Nat.mul_div_cancel' hd).symm⟩

lemma spaced_chain (hs : 0 < s) (h : usable F P T (chain s d)) :
    Spaced s (readings T (chain s d)) := by
  intro p hp q hq he
  obtain ⟨u,hu,hp'⟩ := h.entry hp
  obtain ⟨w,hw,hq'⟩ := h.entry hq
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  obtain ⟨j,_,rfl⟩ := mem_image.mp hw
  have hlt : j < i := by
    by_contra! hr
    have h₁ := Nat.mul_le_mul_right p (Nat.pow_le_pow_right hs hr)
    have h₂ := Nat.mul_lt_mul_of_pos_left he (Nat.pow_pos (n:=j) hs)
    omega
  have hle := Nat.mul_le_mul_right p (Nat.pow_le_pow_right hs hlt)
  rw [pow_succ,Nat.mul_assoc] at hle
  exact Nat.le_of_mul_le_mul_left (hle.trans (hp'.symm.trans hq').le) (Nat.pow_pos hs)

lemma ordinary_budget (hs : 3 ≤ s) (hp : 0 < P) (hf : s^d*F ∣ P) :
    Budget s P (ratio s (d+1)*P) 1 (ordinaryBlock s d P) :=
  (spaced_chain (by omega) (valid_chain hs hp hf)).budget (by omega)
    (ordinary_segment hs hp hf)

/-- An extension costs at most one beyond the length gained by the
radix chain, plus the size bound for the extra probes. -/
theorem extension_budget {b j v n l : ℕ} (hs : 3 ≤ s) (hb : 0 < b)
    (hl : 2^l < 2*s^b) (hv : v=b*2^j) (hn : n=s^v) (hp : 0 < P)
    (hf : n^2*stock s b j l*F ∣ P) :
    Budget s P (n*(ratio s (2*v+1)*P)) (2*2^j+l) (extension s b j l P) := by
  let T := n*(ratio s (2*v+1)*P)
  let K := chain s (3*(b*2^j)+1)
  have hs' : 0 < s := by omega
  have hu : usable F P T K := by
    intro u h
    exact valid_extension hs hb hl hv hn hp hf u (mem_union_left _ h)
  have he : Segment F P T (readings T K) :=
    hu.segment hp (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) (chain_one _ (by omega))
  have hmain := (spaced_chain hs' hu).budget hs' he
  have hc : (readings T (extra s b j l)).card + 1 ≤ 2*2^j+l :=
    (Nat.add_le_add_right card_image_le _).trans (extra_bound s b j l)
  have ht := hmain.extra (B:=readings T (extra s b j l)) hs' le_rfl
  unfold extension
  dsimp only
  rw [← hv,← hn]
  unfold extList readings
  rw [image_union]
  exact ht.weaken hs' (by omega)

end LocalTransfer.Dyadic.Profile.Tree
