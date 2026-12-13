module
public import TwoPrimeWindows.TreeRuns

/-!
# Starting and continuing a stage

The first list bridges the preceding end. The second list supplies
an integer short enough for the successively doubled block lengths.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Tree

open Finset
variable {s P T q F G h t : ℕ} {x : Profile} {a b : ℤ}

lemma representative (h : Strict s q (x.value q)) :
    ∃ a, x.represents q a ∧ s*a.natAbs < q := by
  obtain ⟨z,hz,hl,hu⟩ := h
  refine ⟨z,by unfold represents; simpa using dvd_neg.mpr hz,?_⟩
  rw [← Int.natAbs_natCast s,← Int.natAbs_mul]
  omega

lemma short_unique (hs : 3 ≤ s) (hx : x.represents q a) (hy : x.represents q b)
    (ha : s*a.natAbs < q) (hb : s*b.natAbs < 2*q) : a=b := by
  by_contra hn
  have hh := Int.natAbs_le_of_dvd_ne_zero (hx.diff hy) (sub_ne_zero.mpr hn)
  rw [Int.natAbs_natCast] at hh
  have hq := hh.trans (show (a-b).natAbs ≤ a.natAbs+b.natAbs by omega)
  have he := Nat.mul_le_mul hs hq
  rw [Nat.mul_add] at he
  omega

lemma doubling (hs : 3 ≤ s) (hp : 0 < P) (hx : x.represents P a)
    (ha : s*a.natAbs < P)
    (hh : ∀ i < t, Strict s (2^(i+1)*P) (x.value (2^(i+1)*P))) :
    x.represents (2^t*P) a := by
  induction t with
  | zero => simpa using hx
  | succ i ih =>
    have he := ih (fun j hj => hh j (by omega))
    obtain ⟨z,hz,hle⟩ := representative (hh i (by omega))
    have hm : 2^(i+1)*P=2*(2^i*P) := by rw [pow_succ',Nat.mul_assoc]
    have hd := hz.down (by positivity : 0 < 2^i*P) (by positivity)
      (by rw [hm]; exact dvd_mul_left _ _)
    have heq := short_unique hs he hd (ha.trans_le
      (Nat.le_mul_of_pos_left _ (by positivity))) (hm ▸ hle)
    exact heq.symm ▸ hz

def prep (P F t h : ℕ) :=
  ((range t).image fun i : ℕ => 2^(i+1)*P) ∪
    ((range (h+1)).image fun i : ℕ => 2^i*F*P)

lemma preparation (hs : 3 ≤ s) (hp : 0 < P) (hg : G ∣ P)
    (hf : 1 < F) (ht : t ≤ h) :
    Packed s G P (2^h*F*P) (2*h+2) (prep P F t h) := by
  have hf' : 0 < F := by omega
  have e : Segment G P (2^h*F*P) (prep P F t h) := by
    refine ⟨hp,dvd_mul_left _ _,mem_union_right _ (mem_image.mpr
      ⟨h,mem_range.mpr (by omega),rfl⟩),?_⟩
    intro q he
    rcases mem_union.mp he with he|he
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      have hi' : i+1 ≤ h := (mem_range.mp hi).trans_le ht
      have hgt : 1 < 2^(i+1) := one_lt_pow₀ (by decide) (by omega)
      exact ⟨by simpa using Nat.mul_lt_mul_of_pos_right hgt hp,
        mul_dvd_mul (dvd_mul_of_dvd_left (pow_dvd_pow _ hi') _) (dvd_refl _),
        dvd_mul_of_dvd_right hg _⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      have hi' : i ≤ h := Nat.le_of_lt_succ (mem_range.mp hi)
      have hgt : 1 < 2^i*F := hf.trans_le (Nat.le_mul_of_pos_left _ (by positivity))
      exact ⟨by simpa using Nat.mul_lt_mul_of_pos_right hgt hp,
        mul_dvd_mul (mul_dvd_mul (pow_dvd_pow _ hi') (dvd_refl _)) (dvd_refl _),
        dvd_mul_of_dvd_right hg _⟩
  refine ⟨e,Budget.of_card (by omega) e.lt.le ?_⟩
  unfold prep
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add card_image_le card_image_le).trans
  rw [card_range,card_range]
  omega

lemma prep_route (hs : 3 ≤ s) (hp : 0 < P) (ht : t ≤ h)
    (hl : 2^t < F) (hf : F ≤ 2^(t+1)) :
    Route s P (2^h*F*P) (2*h+2) 0 (prep P F t h) := by
  have hf' : 0 < F := Nat.zero_lt_of_lt hl
  have hd : 2 ≤ s := by omega
  have first (i : ℕ) (hi : i ≤ t) : Walk s P (prep P F t h) (2^i*P) i 0 := by
    induction i with
    | zero => rw [pow_zero,one_mul]; exact .start
    | succ i ih =>
      apply (ih (by omega)).regular
      · rw [pow_succ',Nat.mul_assoc]
        have hx : 0 < 2^i*P := by positivity
        omega
      · exact mem_union_left _ (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)
      · rw [pow_succ',Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hd
  have second (i : ℕ) (hi : i ≤ h) :
      Walk s P (prep P F t h) (2^i*F*P) (t+1+i) 0 := by
    have hm : 2^i*F*P ∈ prep P F t h :=
      mem_union_right _ (mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩)
    induction i with
    | zero =>
      refine (first t le_rfl).regular ?_ hm ?_
      · rw [pow_zero,one_mul]; exact Nat.mul_lt_mul_of_pos_right hl hp
      · rw [pow_zero,one_mul]
        apply (Nat.mul_le_mul_right P hf).trans
        rw [pow_succ',Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ hd
    | succ i ih =>
      have he : 2^(i+1)*F*P = 2*(2^i*F*P) := by ring
      refine (ih (by omega) (mem_union_right _ (mem_image.mpr
        ⟨i,mem_range.mpr (by omega),rfl⟩))).regular ?_ hm ?_
      · rw [he]
        have hx : 0 < 2^i*F*P := by positivity
        omega
      · rw [he]; exact Nat.mul_le_mul_right _ hd
  exact ⟨_,by omega,second h le_rfl⟩

/-- The integer found on the second list also agrees with any short
representative available at the preceding end. -/
theorem preparation_start (hs : 3 ≤ s) (hp : 0 < P) (hf : 1 < F)
    (ht : t ≤ h) (hb : F ≤ 2^(t+1))
    (hh : clear x s (prep P F t h)) :
    ∃ a, x.represents (2^h*F*P) a ∧ s*a.natAbs < F*P ∧
      ∀ z, x.represents P z → s*z.natAbs < P → z = a := by
  have hf' : 0 < F := by omega
  have hi (i : ℕ) (he : i ≤ h) : Strict s (2^i*(F*P)) (x.value (2^i*(F*P))) := by
    rw [← Nat.mul_assoc]
    exact hh _ (mem_union_right _ (mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩))
  have h0 := hi 0 (Nat.zero_le _)
  rw [pow_zero,one_mul] at h0
  obtain ⟨a,hx,ha⟩ := representative h0
  have he := doubling (t:=h) hs (by positivity) hx ha (fun i he => hi (i+1) he)
  rw [← Nat.mul_assoc] at he
  refine ⟨a,he,ha,fun z hz hle => ?_⟩
  have hx' := doubling (t:=t) hs hp hz hle (by
    intro i hi'
    exact hh _ (mem_union_left _ (mem_image.mpr ⟨i,mem_range.mpr hi',rfl⟩)))
  have hd : 2^t*P ∣ 2^h*F*P :=
    mul_dvd_mul (dvd_mul_of_dvd_left (pow_dvd_pow _ ht) _) (dvd_refl _)
  apply short_unique hs hx' (he.down (by positivity) (by positivity) hd)
    (hle.trans_le (Nat.le_mul_of_pos_left _ (by positivity)))
  rw [← Nat.mul_assoc,← pow_succ']
  exact ha.trans_le (Nat.mul_le_mul_right _ hb)

end LocalTransfer.Dyadic.Profile.Tree
