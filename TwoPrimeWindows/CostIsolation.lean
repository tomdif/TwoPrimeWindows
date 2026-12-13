module
public import TwoPrimeWindows.ResidueLimit
public import TwoPrimeWindows.RadixBlock

/-!
# Isolating an integer survivor

The hypothesis in this file asks only about profiles passing *every* test.
Recognition by eventual avoidance implies it. The proof uses a nested
sequence of residue classes and a finite witness from compactness.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Cost

/-- A centered representative with a reserve of c units after scaling. -/
def Small (s c q : ℕ) (b : ℤ) : Prop :=
  ∃ z : ℤ, (q:ℤ) ∣ z-b ∧ s*z.natAbs+c ≤ q

def Pass (s : ℕ) (Q : Set ℕ) (a : ℤ) : Prop :=
  ∀ q ∈ Q, Small s 0 q a

/-- No noninteger profile can pass the whole schedule. -/
def Rigid (s : ℕ) (Q : Set ℕ) : Prop :=
  ∀ x : Profile, (∀ q ∈ Q, Radix.outsideAt x s q) → ∃ a, x.ordinary a

structure Isolated (s : ℕ) (Q : Set ℕ) (a : ℤ) (M : ℕ) : Prop where
  pos : 0 < M
  pass : Pass s Q a
  unique : ∀ b, Pass s Q b → (M:ℤ) ∣ b-a → b = a

variable {s c q p M : ℕ} {Q : Set ℕ} {a b : ℤ} {x : Profile}

lemma small_iff (h : x.represents q a) :
    Small s 0 q a ↔ Radix.outsideAt x s q := by
  have bound (z : ℤ) : s*z.natAbs+0 ≤ q ↔ -(q:ℤ) ≤ s*z ∧ s*z ≤ q := by
    rw [← Int.natAbs_natCast s, ← Int.natAbs_mul, Nat.add_zero]
    simp only [Int.natAbs_natCast]
    omega
  constructor
  · rintro ⟨z,hz,hh⟩
    refine ⟨z,?_,(bound z).mp hh⟩
    unfold represents at *
    simpa using dvd_add hz h
  · rintro ⟨z,hz,hh⟩
    exact ⟨z,hz.diff h,(bound z).mpr hh⟩

private structure Stage (s : ℕ) (Q : Set ℕ) where
  a : ℤ
  M : ℕ
  pass : Pass s Q a
  bound : 2*a.natAbs < M

/-- If none of the integer survivors is isolated, build a profile with
arbitrarily large centered representatives. -/
theorem isolation (pos : ∀ q ∈ Q, 0 < q) (hr : Rigid s Q) :
    ∃ a M, Isolated s Q a M := by
  classical
  by_contra! hn
  have step (t : Stage s Q) : ∃ b : ℤ,
      Pass s Q b ∧ (t.M:ℤ) ∣ b-t.a ∧ t.a.natAbs < b.natAbs := by
    let ht := t.bound
    by_contra! h
    apply hn t.a t.M
    refine ⟨by omega,t.pass,fun b hb hd => ?_⟩
    by_contra hne
    have hh := Int.natAbs_le_of_dvd_ne_zero hd (sub_ne_zero.mpr hne)
    have hle := h b hb hd
    omega
  choose next hnxt using step
  let succ (n : ℕ) (t : Stage s Q) : Stage s Q :=
    ⟨next t,t.M*(n+1)*(2*(next t).natAbs+1),(hnxt t).1,by
      have hm : 0 < t.M := Nat.zero_lt_of_lt t.bound
      have := Nat.le_mul_of_pos_left (2*(next t).natAbs+1)
        (show 0 < t.M*(n+1) by positivity)
      omega⟩
  let u : ℕ → Stage s Q :=
    Nat.rec ⟨0,1,fun q _ => ⟨0,by simp,by simp⟩,by simp⟩ succ
  have hdiv (i : ℕ) : (u i).M ∣ (u (i+1)).M := by
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hindex (i : ℕ) (hi : 0 < i) : i ∣ (u i).M := by
    cases i with
    | zero => omega
    | succ i => exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have habs (i : ℕ) : i ≤ (u i).a.natAbs := by
    induction i with
    | zero => omega
    | succ i ih => exact lt_of_le_of_lt ih (hnxt (u i)).2.2
  obtain ⟨x,hx⟩ := residue_chain (q := fun i => (u i).M)
    (v := fun i => (u i).a) (fun i => Nat.zero_lt_of_lt (u i).bound)
    hdiv (fun i => (hnxt (u i)).2.1)
  have hout (q : ℕ) (hq : q ∈ Q) : Radix.outsideAt x s q := by
    have ht := pos q hq
    have hv := (hx q).down ht (Nat.zero_lt_of_lt (u q).bound) (hindex q ht)
    exact (small_iff hv).mp ((u q).pass q hq)
  obtain ⟨a,ha⟩ := hr x hout
  let i := a.natAbs+1
  have hlt : a.natAbs < (u i).a.natAbs := habs i
  have hb := (u i).bound
  have hd := (ha _ (Nat.zero_lt_of_lt hb)).diff (hx i)
  have he := Int.natAbs_le_of_dvd_ne_zero hd (by omega)
  omega

/-- A finite prefix forces any single prescribed congruence. -/
theorem Isolated.finite (ha : Isolated s Q a M)
    (pos : ∀ q ∈ Q, 0 < q) (hr : Rigid s Q) (hp : 0 < p) :
    ∃ L : ℕ, ∀ b : ℤ, (M:ℤ) ∣ b-a →
      (∀ q ∈ Q, q ≤ L → Small s 0 q b) → (p:ℤ) ∣ b-a := by
  by_contra! h
  choose v hv using h
  obtain ⟨x,hx⟩ := residue_cluster v
  have hout (q : ℕ) (hq : q ∈ Q) : Radix.outsideAt x s q := by
    obtain ⟨k,hk,he⟩ := hx q (pos q hq) q
    exact (small_iff he).mp ((hv k).2.1 q hq hk)
  obtain ⟨b,hb⟩ := hr x hout
  have hpass : Pass s Q b := fun q hq =>
    (small_iff (hb q (pos q hq))).mpr (hout q hq)
  obtain ⟨k,_,hk⟩ := hx M ha.pos 0
  have he := ha.unique b hpass (by
    simpa using dvd_add ((hb M ha.pos).diff hk) (hv k).1)
  obtain ⟨j,_,hj⟩ := hx p hp 0
  subst b
  exact (hv j).2.2 (hj.diff (hb p hp))

lemma Isolated.enlarge {N : ℕ} (ha : Isolated s Q a M) (hN : 0 < N)
    (hd : M ∣ N) : Isolated s Q a N :=
  ⟨hN,ha.pass,fun b hb hb' => ha.unique b hb
    (dvd_trans (show (M:ℤ) ∣ N by exact_mod_cast hd) hb')⟩

lemma Small.add_dvd (ha : Small s 0 q a) (hb : (q:ℤ) ∣ b) : Small s 0 q (a+b) := by
  obtain ⟨z,hz,hh⟩ := ha
  exact ⟨z,by rw [← sub_sub]; exact dvd_sub hz hb,hh⟩

lemma Small.neg (hb : Small s c q b) : Small s c q (-b) := by
  obtain ⟨z,hz,hh⟩ := hb
  exact ⟨-z,by simpa [sub_eq_add_neg,add_comm] using dvd_neg.mpr hz,by simpa using hh⟩

lemma Small.translate (hb : Small s (s*a.natAbs) q b) : Small s 0 q (a+b) := by
  obtain ⟨z,hz,hh⟩ := hb
  refine ⟨a+z,by simpa using hz,?_⟩
  have he := Nat.mul_le_mul_left s (show (a+z).natAbs ≤ z.natAbs+a.natAbs by omega)
  rw [Nat.mul_add] at he
  omega

/-- Choose the sign only at the distinguished coordinate. -/
lemma Small.either (hb : Small s 0 q b) (ha : s*a.natAbs ≤ q) :
    Small s 0 q (a+b) ∨ Small s 0 q (a+ -b) := by
  obtain ⟨z,hz,hh⟩ := hb
  have h (w : ℤ) (hw : w.natAbs ≤ max a.natAbs z.natAbs) : s*w.natAbs+0 ≤ q := by
    rcases le_max_iff.mp hw with h|h
    · simpa using (Nat.mul_le_mul_left s h).trans ha
    · simpa using (Nat.mul_le_mul_left s h).trans (by simpa using hh : s*z.natAbs ≤ q)
  by_cases hc : (a+z).natAbs ≤ max a.natAbs z.natAbs
  · exact .inl ⟨a+z,by simpa using hz,h _ hc⟩
  · exact .inr ⟨a+ -z,by simpa [sub_eq_add_neg,add_comm] using dvd_neg.mpr hz,h _ (by omega)⟩

/-- One cutoff, including the small moduli that we keep fixed. -/
structure Base (s : ℕ) (Q : Set ℕ) (a : ℤ) (M Y : ℕ) extends Isolated s Q a M where
  positive : ∀ q ∈ Q, 0 < q
  first : ∀ q ∈ Q, q ≤ Y → q ∣ M
  reserve : s*a.natAbs ≤ Y

variable {Y : ℕ}

lemma Isolated.base (ha : Isolated s Q a M) (pos : ∀ q ∈ Q, 0 < q)
    (hY : s*a.natAbs ≤ Y) : Base s Q a (M*Y.factorial) Y := by
  have hm := ha.pos
  exact ⟨ha.enlarge (Nat.mul_pos hm (Nat.factorial_pos _)) (dvd_mul_right _ _),pos,
    fun q hq hy => dvd_mul_of_dvd_right (Nat.dvd_factorial (pos q hq) hy) _,hY⟩

lemma Isolated.unbounded (ha : Isolated s Q a M) (pos : ∀ q ∈ Q, 0 < q) (L : ℕ) :
    ∃ q ∈ Q, L < q := by
  by_contra! h
  let m := M * L.factorial
  have hm : 0 < m := Nat.mul_pos ha.pos (Nat.factorial_pos _)
  have he := ha.unique (a+m) (by
    intro q hq
    apply (ha.pass q hq).add_dvd
    exact_mod_cast (dvd_mul_of_dvd_right (Nat.dvd_factorial (pos q hq) (h q hq)) M))
    (by simpa only [add_sub_cancel_left] using
      (show (M:ℤ) ∣ m by exact_mod_cast (dvd_mul_right M L.factorial)))
  omega

lemma Base.early (ha : Base s Q a M Y)
    (hd : (M:ℤ) ∣ b) (hq : q ∈ Q) (hy : q ≤ Y) : Small s 0 q (a+b) :=
  (ha.pass q hq).add_dvd (dvd_trans
    (show (q:ℤ) ∣ M by exact_mod_cast ha.first q hq hy) hd)

/-- A congruence forced by the prefix up to L gives a witness at p. -/
lemma Base.of_prefix (ha : Base s Q a M Y) (hy : Y < p) {L : ℕ}
    (hL : ∀ b : ℤ, (M:ℤ) ∣ b-a →
      (∀ q ∈ Q, q ≤ L → Small s 0 q b) → (p:ℤ) ∣ b-a)
    (b : ℤ) (hd : (M:ℤ) ∣ b)
    (hb : ∀ q ∈ Q, Y < q → q ≤ L → q ≠ p → Small s (s*a.natAbs) q b)
    (hbp : Small s 0 p b) : (p:ℤ) ∣ b := by
  have go (z : ℤ) (hm : (M:ℤ) ∣ z)
      (hh : ∀ q ∈ Q, Y < q → q ≤ L → q ≠ p → Small s (s*a.natAbs) q z)
      (ht : Small s 0 p (a+z)) : (p:ℤ) ∣ z := by
    have he := hL (a+z) (by simpa using hm) (by
      intro q hq hl
      by_cases he : q = p
      · exact he.symm ▸ ht
      rcases lt_or_ge Y q with hy|hy
      · exact (hh q hq hy hl he).translate
      · exact ha.early hm hq hy)
    simpa using he
  rcases hbp.either (ha.reserve.trans hy.le) with ht|ht
  · exact go b hd hb ht
  · exact dvd_neg.mp (go (-b) (dvd_neg.mpr hd)
      (fun q hq h₁ h₂ h₃ => (hb q hq h₁ h₂ h₃).neg) ht)

/-- Finite certificate for a strict packing saving at p. There is no
prime assumption or divisibility relation between the late moduli. -/
theorem Base.witness (ha : Base s Q a M Y) (hr : Rigid s Q)
    (hp : p ∈ Q) (hy : Y < p) :
    ∃ L : ℕ, ∀ b : ℤ, (M:ℤ) ∣ b →
      (∀ q ∈ Q, Y < q → q ≤ L → q ≠ p → Small s (s*a.natAbs) q b) →
      Small s 0 p b → (p:ℤ) ∣ b := by
  obtain ⟨L,hL⟩ := ha.finite ha.positive hr (ha.positive p hp)
  exact ⟨L,ha.of_prefix hy hL⟩

end LocalTransfer.Dyadic.Profile.Cost
