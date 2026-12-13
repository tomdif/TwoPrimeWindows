module
public import TwoPrimeWindows.ReturnCounters
public import TwoPrimeWindows.ReturnTensor

/-!
# A finite bound on orbit length

Every operation preserves the counters and pays for the decrease in
the trimmed cardinality. Take a reachable input of smallest size.
No choice of a future admissible set is part of the induction.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

/-- The numerical parameters. The calibration is separate from
the proof that the operations have the stated costs. -/
structure Budget where
  v : ℕ
  D : ℕ
  B : ℕ
  H : ℕ
  m : ℕ
  R : ℕ
  T : ℕ
  U : ℕ
  u : ℕ
  w : ℕ
  L : ℕ
  E : ℝ
  a : ℝ
  δ : ℝ
  ε : ℝ

namespace Budget
variable (p : Budget)

def singles (d : ℕ) := 2048*(p.w*(d*p.u*p.L)+(2*p.H+1)*(d*p.u*p.L)+1)

def runs (d : ℕ) := 1 + p.singles d + (p.T+1)*p.U

def cost (d n a l g : ℕ) :=
  n * (p.m^2*p.U) + a * (2*p.H*p.runs d + (p.H+1)*p.U) +
    l * (p.H*p.runs d) + g * (p.H+1)

def bound (d : ℕ) := p.H + p.D + p.cost d p.R p.T (2*p.D+1) (p.singles d)

structure Valid (d b : ℕ) : Prop where
  threshold : 30 ≤ p.E
  degree : 0 < p.D
  length : 0 < p.H
  sparse : SparseBounds d p.B b p.v p.H p.m p.R p.T p.U p.ε p.E
  record : RecordBounds p.v b p.L p.E p.a
  precision : Precision d p.B p.H p.v p.δ
  boxes : 1 ≤ ((2^p.u : ℕ):ℝ)*p.δ
  size : p.v+1 ≤ 2^p.w

structure State {d : ℕ} (x : ℕ → Fin d → ℝ) (K : Kernel d)
    (I : Finset ℕ) (n a l g : ℕ) : Prop where
  inside : I ⊆ range p.v
  sparse : Sparse x p.B p.H p.m p.R p.T p.ε I n a
  trims : TrimCount K x p.D p.E I l
  single : SingleCount x p.δ (range p.v) p.H p.u p.L I g
  endpoints : (ends I).card ≤ 1+g+a*p.U
  paid : p.v ≤ p.H + (trim p.H I).card + p.cost d n a l g

variable {p} {b d r n a l g : ℕ} {x : ℕ → Fin d → ℝ}
    {K : Kernel d} {I : Finset ℕ}

theorem start (h : p.Valid d b) (hl : K.Localized p.D r) :
    p.State x K (range p.v) 0 0 0 0 := by
  refine ⟨subset_rfl,.start h.sparse,.start hl,.start,by simpa using ends_range p.v,?_⟩
  have hh := trim_cost p.H (range p.v)
  rw [card_range] at hh
  have hu : p.H * (ends (range p.v)).card ≤ p.H :=
    (Nat.mul_le_mul_left _ (ends_range p.v)).trans_eq (Nat.mul_one _)
  omega

lemma State.size (s : p.State x K I n a l g) : I.card ≤ p.v :=
  (card_le_card s.inside).trans_eq (card_range _)

lemma State.singles (s : p.State x K I n a l g) (h : p.Valid d b) : g ≤ p.singles d :=
  (s.single.limit h.boxes (by simpa using h.size : (range p.v).card+1 ≤ 2^p.w)).le

lemma State.runs (s : p.State x K I n a l g) (h : p.Valid d b) :
    (ends I).card + p.U ≤ p.runs d := by
  have he := s.endpoints
  have hg := s.singles h
  have ha := Nat.mul_le_mul_right p.U s.sparse.rare.le
  rw [Budget.runs,Nat.succ_mul]
  omega

theorem State.stop (s : p.State x K I n a l g) (h : p.Valid d b)
    (hd : I.card < p.D) : p.v ≤ p.bound d := by
  have hi := (card_le_card (trim_sub p.H I)).trans hd.le
  apply s.paid.trans
  have hn := s.sparse.total.le
  have ha := s.sparse.rare.le
  have hg := s.singles h
  have hl := s.trims.limit
  unfold bound cost
  gcongr

/-- A strictly smaller input with the accounting invariant. -/
def Reduces (p : Budget) (x : ℕ → Fin d → ℝ) (K : Kernel d) (I : Finset ℕ) :=
  ∃ J : Finset ℕ, J.card < I.card ∧ ∃ n a l g, p.State x K J n a l g

theorem State.first (s : p.State x K I n a l g) (h : p.Valid d b)
    (o : Orbit x b) (hs : K.Supported p.B)
    {k : Frequency d} (hk : k ∈ K.modes)
    (he : (K.spectrum x).energy (trim p.H I) k ≤ p.E)
    (hw : 1/8 < variation x I k) : p.Reduces x K I := by
  have h₀ := s.paid
  have he' := s.endpoints
  by_cases h₁ : ∃ j ∈ I, p.ε ≤ circleDist (dot k (x j)) ∧
      (p.m:ℝ)*circleDist (dot k (x j)) < 1/2
  · obtain ⟨j,hj,hl,hu⟩ := h₁
    obtain ⟨J,hJ,hc,hd,ht,h'⟩ := s.sparse.moderate h.sparse o (K.models hs x)
      s.size h.length hk he hw hj hl hu
    refine ⟨J,hc,n+1,a+1,l,g,hJ.trans s.inside,h',s.trims.mono hJ,s.single.mono hJ,?_,?_⟩
    · rw [Nat.succ_mul]
      omega
    · have := Nat.mul_le_mul_left (2*p.H) (s.runs h)
      unfold cost at h₀ ⊢
      rw [Nat.succ_mul n,Nat.succ_mul a]
      omega
  push Not at h₁
  obtain ⟨J,hJ,hc,hd,ht,h'⟩ := s.sparse.persistent h.sparse o (K.models hs x)
    s.size hk he hw h₁
  refine ⟨J,hc,n+1,a,l,g,hJ.trans s.inside,h',s.trims.mono hJ,s.single.mono hJ,
    hd.trans he',?_⟩
  unfold cost at h₀ ⊢
  rw [Nat.succ_mul n]
  omega

lemma erase_count {j : ℕ} (hj : j ∈ I) : (I \ I.erase j).card = 1 := by
  rw [card_sdiff_of_subset (erase_subset ..),card_erase_of_mem hj]
  have := card_pos.mpr (show I.Nonempty from ⟨j,hj⟩)
  omega

theorem State.regular (s : p.State x K I n a l g) (h : p.Valid d b)
    (o : Orbit x b) (hs : K.Supported p.B) (hc : p.D ≤ I.card)
    (hr : (K.spectrum x).Regular I (trim p.H I) p.D (K.reserve x I) p.E) :
    p.Reduces x K I := by
  obtain ⟨t,ht,hs₁⟩ := hr.exponent hr.sub subset_rfl
  obtain ⟨q,_,hs₂⟩ := hr.exponent subset_rfl hr.sub
  have he := s.endpoints
  have h₀ := s.paid
  rcases le_or_gt (4*t) q with hq|hq
  · refine ⟨trim p.H I,trim_strict h.length (card_pos.mp (h.degree.trans_le hc)),
      n,a,l+1,g,hr.sub.trans s.inside,s.sparse.mono hr.sub,
      s.trims.advance hr hs₁ ht hs₂ hq,s.single.mono hr.sub,(ends_trim ..).trans he,?_⟩
    have hh := (trim_twice p.H I).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left p.H (Nat.le_of_add_right_le (s.runs h))) _)
    unfold cost at h₀ ⊢
    rw [Nat.succ_mul l]
    omega
  obtain ⟨j,hj,ha⟩ := s.single.advance o hs (card_range _).le s.inside
    h.precision h.record hr hs₁ hs₂ hq
  have hj' := erase_subset j I
  refine ⟨I.erase j,card_erase_lt_of_mem hj,n,a,l,g+1,hj'.trans s.inside,
    s.sparse.mono hj',s.trims.mono hj',ha,?_,?_⟩
  · have hh := ends_remove hj'
    rw [erase_count hj] at hh
    omega
  · have hh := trim_remove p.H hj'
    rw [erase_count hj,mul_one] at hh
    unfold cost at h₀ ⊢
    rw [Nat.succ_mul g]
    omega

theorem State.step (s : p.State x K I n a l g) (h : p.Valid d b)
    (o : Orbit x b) (hs : K.Supported p.B) (hl : K.Localized p.D r)
    (ha : Avoids x r (range p.v)) (hc : p.D ≤ I.card) : p.Reduces x K I := by
  by_cases hw : ∀ k ∈ K.modes, (K.spectrum x).energy (trim p.H I) k ≤ p.E →
      variation x I k ≤ 1/8
  · exact s.regular h o hs hc (K.regular hl ha s.inside hc (trim_sub ..) h.threshold hw)
  push Not at hw
  obtain ⟨k,hk,he,hg⟩ := hw
  exact s.first h o hs hk he hg

/-- The bound for any localized kernel with the indicated support. -/
theorem finite (h : p.Valid d b) (o : Orbit x b)
    (hs : K.Supported p.B) (hl : K.Localized p.D r) (ha : Avoids x r (range p.v)) :
    p.v ≤ p.bound d := by
  classical
  let F := fun c : ℕ => ∃ I : Finset ℕ, I.card = c ∧ ∃ n a l g, p.State x K I n a l g
  have h0 : ∃ c, F c := ⟨p.v,range p.v,card_range _,0,0,0,0,start h hl⟩
  obtain ⟨I,hi,n,a,l,g,s⟩ := Nat.find_spec h0
  rcases lt_or_ge I.card p.D with hI|hI
  · exact s.stop h hI
  obtain ⟨J,hj,hJ⟩ := s.step h o hs hl ha hI
  exact False.elim (Nat.find_min h0 (hj.trans_eq hi) ⟨J,rfl,hJ⟩)

/-- A simultaneous strict return using only numerical inequalities and
the equations of the orbit. No Fourier or combinatorial hypotheses remain. -/
theorem find_return (h : p.Valid d b) (o : Orbit x b)
    (hd : 1 ≤ d) (hr : 1 ≤ r) {e : ℕ} (he : 4*r ≤ 2^e)
    (hD : p.D = (e+6)*d) (hB : p.B = Trig.width r p.D) (hv : p.bound d < p.v) :
    ∃ A ⊆ range p.v, A.Nonempty ∧ ∀ i, circleDist (pointSum x A i) < 1/(r:ℝ) := by
  by_contra! ha
  let K := Trig.tensor d p.B r hr
  have hl : K.Localized p.D r := by
    unfold K
    rw [hB,hD]
    exact Trig.tensor_localized hd hr he
  exact hv.not_ge (finite h o (Trig.tensor_supported d p.B hr) hl (fun A hh hn => ha A hh hn))

end Budget

end
end TwoPrimeWindows.Returns
