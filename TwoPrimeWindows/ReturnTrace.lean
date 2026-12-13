module
public import TwoPrimeWindows.ReturnBudget

/-!
# Simultaneous control of the score on all prefixes

Run the reductions backwards from the longest prefix. Removing the
last available index costs nothing. Paid steps enlarge a single set
of exceptions, and record the lost trimmed positions as well.
-/
@[expose] public section
namespace TwoPrimeWindows.Returns

open Finset
noncomputable section

namespace Budget

variable {p : Budget} {b d r N n a l g H : ℕ} {x : ℕ → Fin d → ℝ}
    {K : Kernel d} {F : Criterion d} {I J W G : Finset ℕ}

lemma ends_crop (hi : I ⊆ range (N+1)) : (ends (I.erase N)).card ≤ (ends I).card := by
  by_cases hn : N ∈ I
  · have hm : N ∈ ends I := mem_ends.mpr ⟨hn,fun hh => lt_irrefl _ (mem_range.mp (hi hh))⟩
    have hs : ends (I.erase N) ⊆ insert (N-1) ((ends I).erase N) := by
      intro j hj
      obtain ⟨hj,hh⟩ := mem_ends.mp hj
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      by_cases he : j+1 = N
      · exact mem_insert.mpr (.inl (by omega))
      exact mem_insert.mpr (.inr (mem_erase.mpr ⟨hne,mem_ends.mpr
        ⟨hj,fun he' => hh (mem_erase.mpr ⟨he,he'⟩)⟩⟩))
    have hu := (card_le_card hs).trans (card_insert_le ..)
    rw [card_erase_of_mem hm] at hu
    have := card_pos.mpr (show (ends I).Nonempty from ⟨N,hm⟩)
    omega
  rw [erase_eq_of_notMem hn]

lemma trim_crop (H : ℕ) (hi : I ⊆ range (N+1)) :
    (trim H I).card + (I.erase N).card ≤ (trim H (I.erase N)).card + I.card := by
  by_cases hn : N ∈ I
  · have hs : trim H I ⊆ insert (N-H) (trim H (I.erase N)) := by
      intro j hj
      by_cases he : j+H = N
      · exact mem_insert.mpr (.inl (by omega))
      have := mem_range.mp (hi (mem_trim.mp hj H le_rfl))
      exact mem_insert.mpr (.inr (mem_trim.mpr fun i hh =>
        mem_erase.mpr ⟨by omega,mem_trim.mp hj i hh⟩))
    have hu := (card_le_card hs).trans (card_insert_le ..)
    rw [card_erase_of_mem hn]
    have := card_pos.mpr (show I.Nonempty from ⟨N,hn⟩)
    omega
  rw [erase_eq_of_notMem hn]

/-- The last inequality tracks the exceptions from earlier, longer
prefixes. The term depending on I makes truncation free. -/
structure Trace (p : Budget) (x : ℕ → Fin d → ℝ) (F : Criterion d)
    (N : ℕ) (W I G : Finset ℕ) (n a l g : ℕ) : Prop where
  state : p.State x F N W I n a l g
  inside : range N \ G ⊆ I
  cut : range (N-p.H) \ G ⊆ trim p.H I
  bound : G.card + I.card ≤ p.H + (trim p.H I).card + 2*p.expense F n a l g

lemma Trace.start (h : p.Valid d b) (c : p.Work x F N W) :
    p.Trace x F N W (range N) ∅ 0 0 0 0 := by
  have s : p.State x F N W (range N) 0 0 0 0 := Budget.start h c
  refine ⟨s,sdiff_subset,?_,?_⟩
  · intro j hj
    have := mem_range.mp (mem_sdiff.mp hj).1
    exact mem_trim.mpr fun i hi => mem_range.mpr (by omega)
  · rw [card_empty,card_range]
    have := s.paid
    omega

lemma Trace.crop (s : p.Trace x F (N+1) W I G n a l g) :
    p.Trace x F N W (I.erase N) G n a l g := by
  have hj := erase_subset N I
  have hi := s.state.inside
  have hh := trim_crop p.H hi
  have hx : I ⊆ insert N (I.erase N) := by
    intro j he
    by_cases ht : j = N
    · exact mem_insert.mpr (.inl ht)
    exact mem_insert.mpr (.inr (mem_erase.mpr ⟨ht,he⟩))
  have hy := (card_le_card hx).trans (card_insert_le ..)
  refine ⟨⟨?_,s.state.sparse.mono hj,s.state.trims.mono hj,s.state.single.mono hj,
    (ends_crop hi).trans s.state.endpoints,?_⟩,?_,?_,?_⟩
  · intro j hj'
    obtain ⟨he,hj'⟩ := mem_erase.mp hj'
    have := mem_range.mp (hi hj')
    exact mem_range.mpr (by omega)
  · have := s.state.paid
    omega
  · intro j hj'
    obtain ⟨he,hn⟩ := mem_sdiff.mp hj'
    exact mem_erase.mpr ⟨(mem_range.mp he).ne,s.inside (mem_sdiff.mpr
      ⟨range_mono (Nat.le_succ _) he,hn⟩)⟩
  · intro j hj'
    obtain ⟨he,hn⟩ := mem_sdiff.mp hj'
    have := mem_range.mp he
    have hs := s.cut (mem_sdiff.mpr ⟨mem_range.mpr (show j < N+1-p.H by omega),hn⟩)
    exact mem_trim.mpr fun i hu => mem_erase.mpr ⟨by omega,mem_trim.mp hs i hu⟩
  · have := s.bound
    omega

lemma Trace.reduce (s : p.Trace x F N W I G n a l g)
    (hr : p.Reduces x F N W I (p.expense F n a l g)) :
    ∃ J : Finset ℕ, J.card < I.card ∧
      ∃ G' : Finset ℕ, G ⊆ G' ∧ ∃ n' a' l' g', p.Trace x F N W J G' n' a' l' g' := by
  obtain ⟨J,hj,hc,n',a',l',g',t,hpay⟩ := hr
  let G' := G ∪ ((I \ J) ∪ (trim p.H I \ trim p.H J))
  have le : G ⊆ G' := subset_union_left
  refine ⟨J,hc,G',le,n',a',l',g',t,?_,?_,?_⟩
  · intro j he
    obtain ⟨he,hn⟩ := mem_sdiff.mp he
    have hh := s.inside (mem_sdiff.mpr ⟨he,fun h => hn (le h)⟩)
    by_contra hw
    exact hn (mem_union.mpr (.inr (mem_union.mpr (.inl (mem_sdiff.mpr ⟨hh,hw⟩)))))
  · intro j he
    obtain ⟨he,hn⟩ := mem_sdiff.mp he
    have hh := s.cut (mem_sdiff.mpr ⟨he,fun h => hn (le h)⟩)
    by_contra hw
    exact hn (mem_union.mpr (.inr (mem_union.mpr (.inr (mem_sdiff.mpr ⟨hh,hw⟩)))))
  · have hu : G'.card ≤ G.card + ((I \ J).card + (trim p.H I \ trim p.H J).card) :=
      (card_union_le ..).trans (Nat.add_le_add_left (card_union_le ..) _)
    rw [card_sdiff_of_subset hj,card_sdiff_of_subset (trim_mono p.H hj)] at hu
    have := card_le_card (trim_mono p.H hj)
    have := s.bound
    omega

lemma Trace.stable (s : p.Trace x F N W I G n a l g) (h : p.Valid d b)
    (c : p.Work x F N W) :
    ∃ G' : Finset ℕ, G ⊆ G' ∧ ∃ J n' a' l' g', p.Trace x F N W J G' n' a' l' g' ∧
      F.spectrum.score J 1 < 6*F.reserve J/5 := by
  classical
  let Q := fun z => ∃ J : Finset ℕ, J.card = z ∧
    ∃ G' : Finset ℕ, G ⊆ G' ∧ ∃ n' a' l' g', p.Trace x F N W J G' n' a' l' g'
  have h0 : ∃ z, Q z := ⟨I.card,I,rfl,G,subset_rfl,n,a,l,g,s⟩
  obtain ⟨J,hj,G',hg,n',a',l',g',t⟩ := Nat.find_spec h0
  refine ⟨G',hg,J,n',a',l',g',t,?_⟩
  by_contra! hh
  obtain ⟨U,hu,V,hv,hrest⟩ := t.reduce (t.state.step h c hh)
  exact Nat.find_min h0 (hu.trans_eq hj) ⟨U,rfl,V,hg.trans hv,hrest⟩

def Ready (p : Budget) (F : Criterion d) (G : Finset ℕ) (m : ℕ) :=
  ∃ J ⊆ range m, range m \ G ⊆ J ∧ range (m-p.H) \ G ⊆ trim p.H J ∧
    F.spectrum.score J 1 < 6*F.reserve J/5

lemma Trace.keep (s : p.Trace x F N W I G n a l g)
    (hh : F.spectrum.score I 1 < 6*F.reserve I/5)
    {U : Finset ℕ} (hu : G ⊆ U) : p.Ready F U N :=
  ⟨I,s.state.inside,(sdiff_subset_sdiff subset_rfl hu).trans s.inside,
    (sdiff_subset_sdiff subset_rfl hu).trans s.cut,hh⟩

lemma Trace.size (s : p.Trace x F N W I G n a l g) (h : p.Valid d b)
    (c : p.Work x F N W) : G.card ≤ 2*p.cap F := by
  have := s.state.cost_le h c
  have := s.bound
  have := card_le_card (trim_sub p.H I)
  rw [Budget.cap]
  omega

theorem Trace.chain (s : p.Trace x F N W I G n a l g) (h : p.Valid d b)
    (c : ∀ m ≤ N, p.Work x F m W) :
    ∃ U : Finset ℕ, G ⊆ U ∧ U.card ≤ 2*p.cap F ∧ ∀ m ≤ N, p.Ready F U m := by
  induction N generalizing I G n a l g with
  | zero =>
    obtain ⟨U,hu,J,n',a',l',g',t,hh⟩ := s.stable h (c 0 le_rfl)
    refine ⟨U,hu,t.size h (c 0 le_rfl),?_⟩
    intro m hm
    rw [show m = 0 by omega]
    exact t.keep hh subset_rfl
  | succ N ih =>
    obtain ⟨U,hu,J,n',a',l',g',t,hh⟩ := s.stable h (c _ le_rfl)
    obtain ⟨V,hv,hc,he⟩ := ih t.crop (fun m hm => c m (by omega))
    refine ⟨V,hu.trans hv,hc,?_⟩
    intro m hm
    rcases Nat.eq_or_lt_of_le hm with h'|h'
    · subst m
      exact t.keep hh hv
    exact he m (by omega)

theorem Work.prefixes (h : p.Valid d b) (c : ∀ m ≤ N, p.Work x F m W) :
    ∃ G : Finset ℕ, G.card ≤ 2*p.cap F ∧ ∀ m ≤ N, p.Ready F G m := by
  obtain ⟨U,_,hc,he⟩ := (Trace.start h (c N le_rfl)).chain h c
  exact ⟨U,hc,he⟩

abbrev Stable (p : Budget) (x : ℕ → Fin d → ℝ) (K : Kernel d) :=
  p.Ready (K.criterion x)

/-- One set covers all exceptional positions for all prefix lengths.
The low-score input itself can depend on the prefix. -/
theorem stable_prefixes (h : p.Valid d b) (c : ∀ m ≤ N, p.Coverage x K m W)
    (o : Orbit x b) (hs : K.Supported p.B) (hl : K.Localized p.D r) :
    ∃ G : Finset ℕ, G.card ≤ 2*p.bound d ∧ ∀ m ≤ N, p.Stable x K G m := by
  obtain ⟨G,hg,hh⟩ := Work.prefixes h (N:=N)
    (fun m hm => (c m hm).work h o hs hl)
  rw [kernel_cap] at hg
  exact ⟨G,hg,hh⟩

end Budget

end
end TwoPrimeWindows.Returns
