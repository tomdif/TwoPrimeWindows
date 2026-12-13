module
public import TwoPrimeWindows.ReturnPrefixLayers
public import TwoPrimeWindows.ReturnCompletion

/-!
# One finite set of correction positions for every prefix

The restrictions of this one set suffice at every length. In
particular, short words require no trailing digits. The choice of a
successful correction is allowed to depend on the whole input word.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

/-- Compactness for sets of uniformly bounded cardinality. A
maximal set occurring as a subset cofinally often is a cluster point
for agreement on every finite interval. -/
lemma frequent_restrictions {k : ℕ} {S : ℕ → Finset ℕ} (hk : ∀ m, (S m).card ≤ k) :
    ∃ P : Finset ℕ, P.card ≤ k ∧ ∀ n : ℕ, ∃ m ≥ n, range n ∩ S m = range n ∩ P := by
  classical
  let F := fun P : Finset ℕ => ∀ n, ∃ m ≥ n, P ⊆ S m
  have size : ∀ P, F P → P.card ≤ k := by
    intro P hp
    obtain ⟨m,_,hh⟩ := hp 0
    exact (card_le_card hh).trans (hk m)
  let T := fun z => ∃ P : Finset ℕ, F P ∧ k-P.card = z
  have h0 : ∃ z, T z := ⟨k,∅,fun n => ⟨n,le_rfl,empty_subset _⟩,by simp⟩
  obtain ⟨P,hp,he⟩ := Nat.find_spec h0
  have hbad (j : ℕ) (hj : j ∉ P) : ¬ F (insert j P) := by
    intro hy
    have hc := size _ hy
    rw [card_insert_of_notMem hj] at hc
    apply Nat.find_min h0 (show k-(P.card+1) < Nat.find h0 by omega)
    exact ⟨insert j P,hy,by rw [card_insert_of_notMem hj]⟩
  have bound (n : ℕ) : ∃ t, ∀ m ≥ t, P ⊆ S m → ∀ j < n, j ∈ S m → j ∈ P := by
    induction n with
    | zero => exact ⟨0,fun _ _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ n ih =>
      obtain ⟨t,ht⟩ := ih
      by_cases hn : n ∈ P
      · refine ⟨t,fun m hm hu j hj hh => ?_⟩
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hj'
        · exact hn
        exact ht m hm hu _ hj' hh
      have hb := hbad n hn
      unfold F at hb
      push Not at hb
      obtain ⟨u,hu⟩ := hb
      refine ⟨max t u,fun m hm hx j hj hh => ?_⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hj'
      · exact False.elim (hu m (by omega) (insert_subset hh hx))
      exact ht m (by omega) hx _ hj' hh
  refine ⟨P,size _ hp,fun n => ?_⟩
  obtain ⟨t,ht⟩ := bound n
  obtain ⟨m,hm,hs⟩ := hp (max n t)
  refine ⟨m,by omega,Subset.antisymm ?_ (inter_subset_inter subset_rfl hs)⟩
  intro j hj
  obtain ⟨hj,hh⟩ := mem_inter.mp hj
  exact mem_inter.mpr ⟨hj,ht m (by omega) hs _ (mem_range.mp hj) hh⟩

variable {b d r : ℕ} {x : ℕ → Fin d → ℝ}

/-- One finite collection of modes and positions serves every
prefix. The set of free digits need only be chosen once per length. -/
theorem prefix_certificates (hd : 1 ≤ d) (hr : 1 ≤ r) (o : Orbit x b) :
    ∃ (M : Finset (Frequency d)) (P : Finset ℕ), P.card ≤ 2*correctionBound b r d ∧
      ∀ v : ℕ, ∃ J ⊆ range v ∩ P,
        Certificate x M b r (returnDepth r d) J (range v \ (range v ∩ P)) := by
  let D := returnDepth r d
  let B := Trig.width r D
  let K := Trig.tensor d B r hr
  let p := Scale.wide (Scale.index b r d) d b D B
  have he : 4*r ≤ 2^(Scale.exponent r) := Nat.le_pow_clog (by decide) _
  have hb : 1 ≤ b := le_trans (by decide : 1 ≤ 2) ((o.lo 0).trans (o.hi 0))
  have hp : 0 < 16*r^4 := Nat.mul_pos (by decide) (Nat.pow_pos hr)
  have fit : Scale.Fits (Scale.index b r d) d b D B :=
    ⟨Scale.index_large ..,hd,hb,Nat.le_mul_of_pos_left _ (by omega : 0 < Scale.exponent r + 6),
      Nat.le_mul_of_pos_left _ hp,Scale.index_room ..⟩
  have hl : K.Localized p.D r := Trig.tensor_localized hd hr he
  have hs : K.Supported p.B := Trig.tensor_supported d B hr
  have h : p.Valid d b := fit.wide_valid
  have small (v : ℕ) : ∃ P : Finset ℕ, P.card ≤ 2*correctionBound b r d ∧
      ∀ m ≤ v, ∃ J ⊆ range m ∩ P, Certificate x K.modes b r p.D J (range m \ P) := by
    obtain ⟨W,hc⟩ := fit.capacity.cover_all h o hs v
    obtain ⟨P,ht,hj⟩ := Budget.certify_prefixes h hc o hs hl fit.prefix_room
    exact ⟨P,ht.trans (Nat.mul_le_mul_left _ (fit.correction_bound.trans
      (Nat.mul_le_mul_left _ (Scale.length_le _ _ hd)))),hj⟩
  choose S ht hs' using small
  obtain ⟨P,hp,hh⟩ := frequent_restrictions ht
  refine ⟨K.modes,P,hp,fun v => ?_⟩
  obtain ⟨m,hm,he⟩ := hh v
  rw [← he,show range v \ (range v ∩ S m) = range v \ S m by ext; simp]
  exact hs' m v hm

theorem prefix_controls (hd : 1 ≤ d) (hr : 1 ≤ r) (o : Orbit x b) :
    ∃ P : Finset ℕ, P.card ≤ 2*correctionBound b r d ∧
      ∀ v : ℕ, ∃ J ⊆ range v ∩ P,
        Controls x b r (returnDepth r d) J (range v \ (range v ∩ P)) := by
  obtain ⟨_,P,hp,hh⟩ := prefix_certificates hd hr o
  refine ⟨P,hp,fun v => ?_⟩
  obtain ⟨J,hj,h⟩ := hh v
  exact ⟨J,hj,h.controls⟩

theorem prefix_completions (hd : 1 ≤ d) (hr : 1 ≤ r) (o : Orbit x b) :
    ∃ P : Finset ℕ, P.card ≤ 2*correctionBound b r d ∧
      ∀ v : ℕ, ∃ J ⊆ range v ∩ P, ∀ C ⊆ range v, ∀ A ⊆ range v \ P,
        2^J.card < 2^(returnDepth r d) * (completions x r (range v ∩ P) J A C).card := by
  obtain ⟨P,hp,hh⟩ := prefix_controls hd hr o
  have hb : 1 ≤ b := le_trans (by decide : 1 ≤ 2) ((o.lo 0).trans (o.hi 0))
  refine ⟨P,hp,fun v => ?_⟩
  obtain ⟨J,hj,h⟩ := hh v
  exact ⟨J,hj,fun _ hc _ ha => h.count hb hj
    (ha.trans (sdiff_subset_sdiff subset_rfl inter_subset_right)) hc⟩

/-- A single set of correction positions serves every prefix,
every target subset sum of that prefix and every exterior word.
Only positions inside the current prefix are ever used. -/
theorem prefix_completion (hd : 1 ≤ d) (hr : 1 ≤ r) (o : Orbit x b) :
    ∃ P : Finset ℕ, P.card ≤ 2*correctionBound b r d ∧
      ∀ v : ℕ, ∀ C ⊆ range v, ∀ A ⊆ range v \ P, ∃ B ⊆ range v ∩ P,
        ∀ i, circleDist (pointSum x A i + pointSum x B i - pointSum x C i) < 1/(r:ℝ) := by
  obtain ⟨P,hp,hh⟩ := prefix_controls hd hr o
  have hb : 1 ≤ b := le_trans (by decide : 1 ≤ 2) ((o.lo 0).trans (o.hi 0))
  refine ⟨P,hp,fun v => ?_⟩
  obtain ⟨J,hj,h⟩ := hh v
  exact fun C hc A ha => h.completes hb hj C hc A
    (ha.trans (sdiff_subset_sdiff subset_rfl inter_subset_right))

end
end TwoPrimeWindows.Returns
