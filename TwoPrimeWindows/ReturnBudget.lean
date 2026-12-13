module
public import TwoPrimeWindows.ReturnCounters
public import TwoPrimeWindows.ReturnTensor

/-!
# Counting and existence from a common deletion argument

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

lemma Kernel.regular_of_score {d r D : ℕ} {I C : Finset ℕ} {K : Kernel d}
    {E : ℝ} {x : ℕ → Fin d → ℝ} (hl : K.Localized D r)
    (hC : C ⊆ I) (he : 30 ≤ E)
    (low : ∀ k ∈ K.modes, (K.spectrum x).energy C k ≤ E → variation x I k ≤ 1/8)
    (hs : 6*K.reserve x I/5 ≤ (K.spectrum x).score I 1) :
    (K.spectrum x).Regular I C D (K.reserve x I) E := by
  refine ⟨hC,he,?_,?_,hs⟩
  · linarith only [K.reserve_min hl x I,show 0 < (1/2:ℝ)^D by positivity]
  · apply sum_le_sum_of_subset_of_nonneg _ (fun k hk _ => K.nonneg k (mem_filter.mp hk).1)
    intro k hk
    obtain ⟨hm,hlow⟩ := (K.spectrum x).mem_low.mp hk
    exact mem_filter.mpr ⟨hm,low k hm hlow⟩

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

/-- N is the actual orbit length. The auxiliary parameter v need only
bound the number of candidate positions. The two hypotheses are used
at inputs reached before the deletion budget is exhausted. -/
structure Coverage {d : ℕ} (x : ℕ → Fin d → ℝ) (K : Kernel d)
    (N : ℕ) (W : Finset ℕ) : Prop where
  size : W.card ≤ p.v
  peak : ∀ {I : Finset ℕ} {k : Frequency d}, I ⊆ range N →
    (range N \ I).card + p.D ≤ p.bound d → 1/8 < variation x I k →
    ∃ j ∈ I, 2*((p.R:ℝ)*p.ε) < circleDist (dot k (x j))
  hits : ∀ {I : Finset ℕ} {t q : ℕ}, I ⊆ range N →
    (range N \ I).card + p.D ≤ p.bound d →
    (K.spectrum x).Regular I (trim p.H I) p.D (K.reserve x I) p.E →
    (K.spectrum x).Level I (K.reserve x I) p.E t →
    (K.spectrum x).Level (trim p.H I) (K.reserve x I) p.E q → q < 4*t →
    Hits (band p.H) I (candidates (Approx x p.δ) W p.H (d*p.u) p.L {trim p.H I ∩ W})

structure State {d : ℕ} (x : ℕ → Fin d → ℝ) (K : Kernel d)
    (N : ℕ) (W I : Finset ℕ) (n a l g : ℕ) : Prop where
  inside : I ⊆ range N
  sparse : Sparse x p.B p.H p.m p.R p.T p.ε I n a
  trims : TrimCount K x p.D p.E I l
  single : SingleCount x p.δ W p.H p.u p.L I g
  endpoints : (ends I).card ≤ 1+g+a*p.U
  paid : N ≤ p.H + (trim p.H I).card + p.cost d n a l g

variable {p} {b d r N n a l g : ℕ} {x : ℕ → Fin d → ℝ}
    {K : Kernel d} {I W : Finset ℕ}

lemma Coverage.full (h : p.Valid d b) (o : Orbit x b) (hs : K.Supported p.B) :
    p.Coverage x K p.v (range p.v) := by
  refine ⟨(card_range _).le,?_,?_⟩
  · intro I k hi _ hw
    exact peak_of_variation ((card_le_card hi).trans (card_range _).le)
      h.sparse.tau h.sparse.total hw
  intro I t q hi _ hr ht hq hh
  rw [inter_eq_left.mpr ((trim_sub ..).trans hi)]
  exact orbit_hits o (K.models hs x) (card_range _).le hi h.precision h.record
    (K.centered x) hr.pos ht hq hh

theorem start (h : p.Valid d b) (hl : K.Localized p.D r) :
    p.State x K N W (range N) 0 0 0 0 := by
  refine ⟨subset_rfl,.start h.sparse,.start hl,.start,by simpa using ends_range N,?_⟩
  have hh := trim_cost p.H (range N)
  rw [card_range] at hh
  have hu : p.H * (ends (range N)).card ≤ p.H :=
    (Nat.mul_le_mul_left _ (ends_range N)).trans_eq (Nat.mul_one _)
  omega

lemma State.singles (s : p.State x K N W I n a l g) (h : p.Valid d b)
    (c : p.Coverage x K N W) : g ≤ p.singles d :=
  (s.single.limit h.boxes ((Nat.succ_le_succ c.size).trans h.size)).le

lemma State.runs (s : p.State x K N W I n a l g) (h : p.Valid d b)
    (c : p.Coverage x K N W) :
    (ends I).card + p.U ≤ p.runs d := by
  have he := s.endpoints
  have hg := s.singles h c
  have ha := Nat.mul_le_mul_right p.U s.sparse.rare.le
  rw [Budget.runs,Nat.succ_mul]
  omega

lemma State.cost_le (s : p.State x K N W I n a l g) (h : p.Valid d b)
    (c : p.Coverage x K N W) :
    p.cost d n a l g ≤ p.cost d p.R p.T (2*p.D+1) (p.singles d) := by
  have hn := s.sparse.total.le
  have ha := s.sparse.rare.le
  have hg := s.singles h c
  have hl := s.trims.limit
  unfold cost
  gcongr

/-- The trimmed-set accounting controls actual deletions at every
prefix of the process, including the last step. -/
theorem State.trimmed (s : p.State x K N W I n a l g) (h : p.Valid d b)
    (c : p.Coverage x K N W) :
    (range N \ trim p.H I).card + p.D ≤ p.bound d := by
  have hm := s.cost_le h c
  rw [card_sdiff_of_subset ((trim_sub ..).trans s.inside),card_range,bound]
  have := s.paid
  omega

theorem State.deletions (s : p.State x K N W I n a l g) (h : p.Valid d b)
    (c : p.Coverage x K N W) : (range N \ I).card + p.D ≤ p.bound d := by
  exact (Nat.add_le_add_right (card_le_card
    (sdiff_subset_sdiff subset_rfl (trim_sub p.H I))) _).trans (s.trimmed h c)

/-- A strict reduction pays for all lost trimmed positions, even
if the input had already accumulated slack. -/
def Reduces (p : Budget) (x : ℕ → Fin d → ℝ) (K : Kernel d) (N : ℕ)
    (W I : Finset ℕ) (spent : ℕ) :=
  ∃ J ⊆ I, J.card < I.card ∧ ∃ n a l g, p.State x K N W J n a l g ∧
    (trim p.H I).card + spent ≤ (trim p.H J).card + p.cost d n a l g

lemma State.reduce (s : p.State x K N W I n a l g) {J : Finset ℕ} {n' a' l' g' : ℕ}
    (hj : J ⊆ I) (hc : J.card < I.card)
    (hs : Sparse x p.B p.H p.m p.R p.T p.ε J n' a')
    (ht : TrimCount K x p.D p.E J l') (hg : SingleCount x p.δ W p.H p.u p.L J g')
    (he : (ends J).card ≤ 1+g'+a'*p.U)
    (hh : (trim p.H I).card + p.cost d n a l g ≤
      (trim p.H J).card + p.cost d n' a' l' g') :
    p.Reduces x K N W I (p.cost d n a l g) :=
  ⟨J,hj,hc,n',a',l',g',⟨hj.trans s.inside,hs,ht,hg,he,by have := s.paid; omega⟩,hh⟩

theorem State.first (s : p.State x K N W I n a l g) (h : p.Valid d b)
    (c : p.Coverage x K N W) (o : Orbit x b) (hs : K.Supported p.B)
    {k : Frequency d} (hk : k ∈ K.modes)
    (he : (K.spectrum x).energy (trim p.H I) k ≤ p.E)
    (hw : 1/8 < variation x I k) : p.Reduces x K N W I (p.cost d n a l g) := by
  have he' := s.endpoints
  have hw' := c.peak s.inside (s.deletions h c) hw
  by_cases h₁ : ∃ j ∈ I, p.ε ≤ circleDist (dot k (x j)) ∧
      (p.m:ℝ)*circleDist (dot k (x j)) < 1/2
  · obtain ⟨j,hj,hl,hu⟩ := h₁
    obtain ⟨J,hJ,hc,hd,ht,h'⟩ := s.sparse.moderate_peak h.sparse o (K.models hs x)
      h.length hk he hw' hj hl hu
    refine s.reduce hJ hc h' (s.trims.mono hJ) (s.single.mono hJ) ?_ ?_
    · rw [Nat.succ_mul]
      omega
    · have := Nat.mul_le_mul_left (2*p.H) (s.runs h c)
      unfold cost
      rw [Nat.succ_mul n,Nat.succ_mul a]
      omega
  push Not at h₁
  obtain ⟨J,hJ,hc,hd,ht,h'⟩ := s.sparse.persistent_peak h.sparse o (K.models hs x)
    hk he hw' h₁
  refine s.reduce hJ hc h' (s.trims.mono hJ) (s.single.mono hJ) (hd.trans he') ?_
  unfold cost
  rw [Nat.succ_mul n]
  omega

lemma erase_count {j : ℕ} (hj : j ∈ I) : (I \ I.erase j).card = 1 := by
  rw [card_sdiff_of_subset (erase_subset ..),card_erase_of_mem hj]
  have := card_pos.mpr (show I.Nonempty from ⟨j,hj⟩)
  omega

theorem State.regular (s : p.State x K N W I n a l g) (h : p.Valid d b)
    (c : p.Coverage x K N W)
    (hr : (K.spectrum x).Regular I (trim p.H I) p.D (K.reserve x I) p.E) :
    p.Reduces x K N W I (p.cost d n a l g) := by
  obtain ⟨t,ht,hs₁⟩ := hr.exponent hr.sub subset_rfl
  obtain ⟨q,_,hs₂⟩ := hr.exponent subset_rfl hr.sub
  have hne : I.Nonempty := by
    by_contra! hn
    have hy := hs₁.abundant
    have hm := hr.pos
    have he : 0 ≤ p.E := le_trans (by norm_num) h.threshold
    rw [hn] at hy hm
    simp [Spectrum.high,Spectrum.energy,not_lt.mpr he] at hy
    linarith only [hy,hm]
  have he := s.endpoints
  rcases le_or_gt (4*t) q with hq|hq
  · refine s.reduce hr.sub (trim_strict h.length hne) (s.sparse.mono hr.sub)
      (s.trims.advance hr hs₁ ht hs₂ hq) (s.single.mono hr.sub) ((ends_trim ..).trans he) ?_
    have hh := (trim_twice p.H I).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left p.H (Nat.le_of_add_right_le (s.runs h c))) _)
    unfold cost
    rw [Nat.succ_mul l]
    omega
  obtain ⟨j,hj,ha⟩ := s.single.advance_of_hits
    (c.hits s.inside (s.deletions h c) hr hs₁ hs₂ hq)
  have hj' := erase_subset j I
  refine s.reduce hj' (card_erase_lt_of_mem hj) (s.sparse.mono hj') (s.trims.mono hj') ha ?_ ?_
  · have hh := ends_remove hj'
    rw [erase_count hj] at hh
    omega
  · have hh := trim_remove p.H hj'
    rw [erase_count hj,mul_one] at hh
    unfold cost
    rw [Nat.succ_mul g]
    omega

theorem State.step (s : p.State x K N W I n a l g) (h : p.Valid d b)
    (c : p.Coverage x K N W) (o : Orbit x b) (hs : K.Supported p.B) (hl : K.Localized p.D r)
    (ha : 6*K.reserve x I/5 ≤ (K.spectrum x).score I 1) : p.Reduces x K N W I (p.cost d n a l g) := by
  by_cases hw : ∀ k ∈ K.modes, (K.spectrum x).energy (trim p.H I) k ≤ p.E →
      variation x I k ≤ 1/8
  · exact s.regular h c (Kernel.regular_of_score hl (trim_sub ..) h.threshold hw ha)
  push Not at hw
  obtain ⟨k,hk,he,hg⟩ := hw
  exact s.first h c o hs hk he hg

/-- Stop at a small score, independently of all later shifts. -/
theorem stable (h : p.Valid d b) (c : p.Coverage x K N W) (o : Orbit x b)
    (hs : K.Supported p.B) (hl : K.Localized p.D r) :
    ∃ I ⊆ range N, (range N \ trim p.H I).card + p.D ≤ p.bound d ∧
      (K.spectrum x).score I 1 < 6*K.reserve x I/5 := by
  classical
  let F := fun z : ℕ => ∃ I : Finset ℕ, I.card = z ∧ ∃ n a l g, p.State x K N W I n a l g
  have h0 : ∃ z, F z := ⟨N,range N,card_range _,0,0,0,0,start h hl⟩
  obtain ⟨I,hi,n,a,l,g,s⟩ := Nat.find_spec h0
  refine ⟨I,s.inside,s.trimmed h c,?_⟩
  have hn : ¬ p.Reduces x K N W I (p.cost d n a l g) := by
    rintro ⟨J,_,hj,n',a',l',g',hJ,_⟩
    exact Nat.find_min h0 (hj.trans_eq hi) ⟨J,rfl,n',a',l',g',hJ⟩
  exact lt_of_not_ge (fun hh => hn (s.step h c o hs hl hh))

/-- The score forces a large proportion of returning subsets. -/
theorem stop (h : p.Valid d b) (c : p.Coverage x K N W) (o : Orbit x b)
    (hs : K.Supported p.B) (hl : K.Localized p.D r) :
    ∃ I ⊆ range N, (range N \ I).card + p.D ≤ p.bound d ∧
      2^I.card < 2^p.D * (returning x r I).card := by
  obtain ⟨I,hi,hd,hscore⟩ := stable h c o hs hl
  refine ⟨I,hi,(Nat.add_le_add_right (card_le_card
    (sdiff_subset_sdiff subset_rfl (trim_sub p.H I))) _).trans hd,?_⟩
  exact lt_of_not_ge (fun hh => hscore.not_ge (K.start_count hl hh).le)

/-- Conditioning on at most bound(d)-D zero digits yields a fraction
strictly greater than 2^(-D). -/
theorem condition (h : p.Valid d b) (c : p.Coverage x K N W) (o : Orbit x b)
    (hs : K.Supported p.B) (hl : K.Localized p.D r) (_hr : 1 ≤ r) :
    ∃ I ⊆ range N, (range N \ I).card + p.D ≤ p.bound d ∧
      2^I.card < 2^p.D * (returning x r I).card := by
  exact stop h c o hs hl

/-- A probability lower bound for the unconditioned choices. -/
theorem proportion (h : p.Valid d b) (c : p.Coverage x K N W) (o : Orbit x b)
    (hs : K.Supported p.B) (hl : K.Localized p.D r) (hr : 1 ≤ r) :
    2^N < 2^(p.bound d) * (returning x r (range N)).card := by
  obtain ⟨I,hi,hb,hI⟩ := condition h c o hs hl hr
  have he : (range N \ I).card + I.card = N := (card_sdiff_add_card_eq_card hi).trans (card_range _)
  calc
    _ = 2^(range N \ I).card * 2^I.card := by rw [← pow_add,he]
    _ < 2^(range N \ I).card * (2^p.D * (returning x r I).card) :=
      Nat.mul_lt_mul_of_pos_left hI (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc,← pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hb)
        (card_le_card (returning_mono hi))

/-- The bound for any localized kernel with the indicated support. -/
theorem finite (h : p.Valid d b) (o : Orbit x b)
    (hs : K.Supported p.B) (hl : K.Localized p.D r) (ha : Avoids x r (range p.v)) :
    p.v ≤ p.bound d := by
  obtain ⟨I,hi,hb,hI⟩ := stop h (Coverage.full h o hs) o hs hl
  have hc : I.card < p.D := by
    by_contra! hh
    exact hI.not_ge (ha.count hi hh)
  rw [card_sdiff_of_subset hi,card_range] at hb
  omega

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
