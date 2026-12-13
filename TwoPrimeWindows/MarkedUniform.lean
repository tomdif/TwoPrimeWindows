module
public import TwoPrimeWindows.MarkedCompression

/-!
# A short uniform list for a full cyclic grid

Two short lists of doublings, one for each sign, supply the initial
accuracy. The block lift then almost doubles it at each step.
-/
@[expose] public section
namespace TwoPrimeWindows.Marked

open Finset TwoPrimeWindows.Returns LocalTransfer.Dyadic.Profile.Tree
noncomputable section
variable {s v i j p k n u d H t : ℕ} {M U A : Finset ℕ}

variable {m L R w : ℕ}

lemma mod_reverse (hn : 0 < n) (hr : 0 < k%n) :
    phase n k (n-1) = n-k%n := by
  have hp : phase n k 1 = k%n := by simp [phase]
  have hz : phase n k (1+(n-1)) = 0 := by
    rw [Nat.add_sub_of_le hn,phase,Nat.mod_eq_zero_of_dvd (dvd_mul_right ..)]
  rw [phase_add,hp] at hz
  have h₁ := phase_lt hn k (n-1)
  have h₂ := Nat.mod_lt k hn
  obtain ⟨a,ha⟩ := Nat.dvd_of_mod_eq_zero hz
  have hu : a < 2 := Nat.lt_of_mul_lt_mul_left (by omega : n*a < n*2)
  have hh : a ≠ 0 := fun h => by rw [h,mul_zero] at ha; omega
  rw [show a=1 by omega,mul_one] at ha
  omega

def initial (n w : ℕ) := insert 1 (doubles 1 w) ∪ insert (n-1) (doubles (n-1) w)

lemma initial_size (n w : ℕ) : (initial n w).card ≤ 2*(w+1) := by
  have hu (u : ℕ) : (insert u (doubles u w)).card ≤ w+1 :=
    (card_insert_le ..).trans (Nat.add_le_add_right (card_image_le.trans (card_range _).le) _)
  rw [two_mul]
  exact (card_union_le ..).trans (Nat.add_le_add (hu 1) (hu (n-1)))

theorem initial_slim (hs : 3 ≤ s) (hn : 0 < n) (hw : s^2 ≤ 2^w) :
    Slim s n 2 (initial n w) := by
  intro k hmiss
  have h₁ : ∀ u ∈ insert 1 (doubles 1 w), ¬Detects s n k u :=
    fun u hu => hmiss u (mem_union_left _ hu)
  have h₂ : ∀ u ∈ insert (n-1) (doubles (n-1) w), ¬Detects s n k u :=
    fun u hu => hmiss u (mem_union_right _ hu)
  have hit : phase n k 1 = k%n := by simp [phase]
  rcases lt_or_ge (s*phase n k 1) n with hh|hh
  · have hx := double_bound (l:=w) hs hh (fun _ hm => h₁ _ (mem_insert_of_mem hm))
    rw [hit] at hx
    exact Tiny.low ((Nat.mul_le_mul_right _ hw).trans_lt hx)
  have hi : (s-1)*n ≤ s*phase n k 1 :=
    not_lt.mp fun hl => h₁ _ (mem_insert_self ..) ⟨hh,hl⟩
  rw [hit] at hh hi
  have he := Nat.mod_lt k hn
  have hp : 0 < k%n := Nat.pos_of_ne_zero fun hz => by rw [hz,mul_zero] at hh; omega
  have hz := mod_reverse hn hp
  have hlow : s*phase n k (n-1) < n := by
    apply unhit (h₂ _ (mem_insert_self ..))
    rw [hz,Nat.mul_sub]
    rw [Nat.sub_mul,one_mul] at hi
    have hu := Nat.mul_le_mul_right n (show 2 ≤ s-1 by omega)
    omega
  have hx := double_bound (l:=w) hs hlow (fun _ hm => h₂ _ (mem_insert_of_mem hm))
  rw [hz] at hx
  exact Tiny.high he.le ((Nat.mul_le_mul_right _ hw).trans_lt hx)

def seed (s : ℕ) := 2*(Nat.clog 2 (s^2) + 1)

def cost (s L : ℕ) := L + Nat.clog 2 L + seed s

lemma uniform (hs : 3 ≤ s) (hn : 0 < n) (hu : L ≤ 2^u+1) :
    ∃ U : Finset ℕ, U.card ≤ L+u+seed s ∧ Slim s n L U := by
  induction u generalizing L with
  | zero =>
    have h : L ≤ 2 := by simpa using hu
    let w := Nat.clog 2 (s^2)
    refine ⟨initial n w,(initial_size ..).trans (Nat.le_add_left _ _),?_⟩
    intro k hk
    exact (initial_slim hs hn (Nat.le_pow_clog (by decide) (s^2)) k hk).mono (by omega) h
  | succ u ih =>
    by_cases hm : L ≤ 2^u+1
    · obtain ⟨U,hU,hh⟩ := ih hm
      exact ⟨U,by omega,hh⟩
    rw [pow_succ] at hu
    obtain ⟨U,hU,hh⟩ := ih (le_refl (2^u+1))
    obtain ⟨V,hv,hV⟩ := hh.step hs hn (d:=L-(2^u+1)) (by omega)
    rw [show 2^u+1+(L-(2^u+1)) = L by omega] at hV
    exact ⟨V,by omega,hV⟩

theorem slim (hs : 3 ≤ s) (hn : 0 < n) (L : ℕ) :
    ∃ U : Finset ℕ, U.card ≤ cost s L ∧ Slim s n L U :=
  uniform hs hn ((Nat.le_pow_clog (by decide : 1 < 2) L).trans (Nat.le_succ _))

lemma Tiny.mul_vanish (hs : 3 ≤ s) (hv : k < s^(v+L)) (hd : s^v ∣ k)
    (h : Tiny s (s^(v+L)) L k) : k = 0 := by
  by_contra hn
  have hp : 0 < s := by omega
  have hpow : 0 < s^(v+L) := Nat.pow_pos hp
  have hh := h.dichotomy hpow
  rw [Nat.mod_eq_of_lt hv] at hh
  have hl := Nat.le_of_dvd (by omega : 0 < k) hd
  have hu : s^v ≤ s^(v+L)-k := Nat.le_of_dvd (by omega)
    (Nat.dvd_sub (Nat.pow_dvd_pow s (by omega)) hd)
  rw [pow_add,mul_comm (s^v)] at hh
  rcases hh with hh|hh
  · exact hh.not_ge (Nat.mul_le_mul_left _ hl)
  rw [pow_add,mul_comm (s^v)] at hu
  exact hh.not_ge (Nat.mul_le_mul_left _ hu)

/-- Cover an unrestricted grid at a cost of L plus a logarithm and
a constant depending on the base. -/
theorem full_grid (hs : 3 ≤ s) (L : ℕ) :
    ∃ U : Finset ℕ, U.card ≤ cost s L ∧
      ∀ k, 0 < k → k < s^L → ∃ u ∈ U, Detects s (s^L) k u := by
  obtain ⟨U,hU,h⟩ := slim hs (Nat.pow_pos (by omega : 0 < s) (n:=L)) L
  refine ⟨U,hU,?_⟩
  intro k hk hv
  by_contra! hm
  have hx := h k hm
  exact hk.ne' (Tiny.mul_vanish (v:=0) (L:=L) hs (by simpa) (by simp) (by simpa))

end
end TwoPrimeWindows.Marked
