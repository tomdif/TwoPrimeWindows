module
public import TwoPrimeWindows.TreeBudget

/-!
# A lower bound from a sequence of tests inside a stage

Only some of the tests are needed. Along the selected sequence the
ratio of successive moduli is at most s. Each step of ratio at most
s-1 earns an extra factor of s/(s-1). We allow a general nonnegative
exponent in a step so that the two cases have a common rule.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Tree

open Finset

inductive Walk (s P : ℕ) (A : Finset ℕ) : ℕ → ℕ → ℕ → Prop
  | start : Walk s P A P 0 0
  | step {p q n k e : ℕ} (w : Walk s P A p n k) (h : p < q) (hq : q ∈ A)
      (he : s^e*q ≤ (s-1)^e*(s*p)) : Walk s P A q (n+1) (k+e)

def Route (s P T n k : ℕ) (A : Finset ℕ) : Prop :=
  ∃ r ≤ n, Walk s P A T r k

variable {s P T U n k l e p q X : ℕ} {A B : Finset ℕ}

lemma Walk.subset (h : Walk s P A T n k) (ha : A ⊆ B) : Walk s P B T n k := by
  induction h with
  | start => exact .start
  | step _ hp hq he ih => exact .step ih hp (ha hq) he

lemma Walk.append (h : Walk s P A T n k) (h' : Walk s T B U l e) :
    Walk s P (A ∪ B) U (n+l) (k+e) := by
  induction h' with
  | start => exact h.subset subset_union_left
  | step _ hp hq he ih =>
    rw [← Nat.add_assoc k]
    exact .step ih hp (mem_union_right _ hq) he

lemma Walk.regular (h : Walk s P A p n k) (hp : p < q) (hq : q ∈ A) (he : q ≤ s*p) :
    Walk s P A q (n+1) k :=
  .step (e:=0) h hp hq (by simpa using he)

lemma Walk.short (h : Walk s P A p n k) (hp : p < q) (hq : q ∈ A) (he : q ≤ (s-1)*p) :
    Walk s P A q (n+1) (k+1) := by
  apply h.step hp hq
  rw [pow_one,pow_one]
  exact (Nat.mul_le_mul_left s he).trans (le_of_eq (by ring))

lemma Walk.gain (h : Walk s P A T n k) : s^k*T ≤ (s-1)^k*(s^n*P) := by
  induction h with
  | start => simp
  | @step p q n k e _ _ _ he ih =>
    calc
      _ = s^k*(s^e*q) := by rw [pow_add,Nat.mul_assoc]
      _ ≤ s^k*((s-1)^e*(s*p)) := Nat.mul_le_mul_left _ he
      _ = (s-1)^e*s*(s^k*p) := by ring
      _ ≤ (s-1)^e*s*((s-1)^k*(s^n*P)) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_add _ k e,pow_succ]; ring

lemma erase_gain (hs : 0 < s) {x y : ℕ} (h : s^k*x ≤ (s-1)^k*y) : x ≤ y :=
  Nat.le_of_mul_le_mul_left
    (h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le s 1) k)))
    (Nat.pow_pos hs)

lemma Walk.length (h : Walk s P A T n k) (hx : T ≤ X) : n ≤ queries A X := by
  induction h generalizing X with
  | start => exact Nat.zero_le _
  | @step p q n k e _ hp hq _ ih =>
    have h₀ : q ∉ A.filter (fun r => r ≤ p) := fun hh =>
      (not_le.mpr hp) (mem_filter.mp hh).2
    have h₁ : insert q (A.filter fun r => r ≤ p) ⊆ A.filter (fun r => r ≤ X) := by
      intro r hr
      rcases mem_insert.mp hr with rfl|hr
      · exact mem_filter.mpr ⟨hq,hx⟩
      · obtain ⟨hr,hr'⟩ := mem_filter.mp hr
        exact mem_filter.mpr ⟨hr,hr'.trans (hp.le.trans hx)⟩
    have hh := card_le_card h₁
    rw [card_insert_of_notMem h₀] at hh
    exact (Nat.succ_le_succ (ih le_rfl)).trans hh

lemma Walk.partial_bound (h : Walk s P A T n k) (hs : 0 < s) (hx : X ≤ T) :
    X ≤ s^(queries A X+1)*P := by
  induction h with
  | start => exact hx.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos hs))
  | @step p q n k e w _ _ he ih =>
    rcases le_or_gt X p with hp|hp
    · exact ih hp
    calc
      _ ≤ s*p := hx.trans (erase_gain hs he)
      _ ≤ s*(s^n*P) := Nat.mul_le_mul_left _ (erase_gain hs w.gain)
      _ = s^(n+1)*P := by rw [pow_succ',Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hs (Nat.succ_le_succ
        (w.length hp.le)))

lemma Route.append (h : Route s P T n k A) (h' : Route s T U l e B) :
    Route s P U (n+l) (k+e) (A ∪ B) := by
  obtain ⟨_,hn,h⟩ := h
  obtain ⟨_,hl,h'⟩ := h'
  exact ⟨_,Nat.add_le_add hn hl,h.append h'⟩

lemma Route.weaken (h : Route s P T n k A) (he : n ≤ l) : Route s P T l k A := by
  obtain ⟨r,hr,hw⟩ := h
  exact ⟨r,hr.trans he,hw⟩

lemma Route.upper (h : Route s P T n k A) (hs : 0 < s) : T ≤ s^n*P := by
  obtain ⟨_,hn,hw⟩ := h
  exact (erase_gain hs hw.gain).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hs hn))

lemma Route.gain (h : Route s P T n k A) (hs : 0 < s) :
    s^k*T ≤ (s-1)^k*(s^A.card*P) := by
  obtain ⟨_,_,hw⟩ := h
  have hc := (hw.length le_rfl).trans (queries_le _ _)
  exact hw.gain.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right hs hc)))

lemma Route.partial_bound (h : Route s P T n k A) (hs : 0 < s) (hx : X ≤ T) :
    X ≤ s^(queries A X+1)*P := by
  obtain ⟨_,_,hw⟩ := h
  exact hw.partial_bound hs hx

end LocalTransfer.Dyadic.Profile.Tree
