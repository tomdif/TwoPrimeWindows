module
public import TwoPrimeWindows.MiddleRows

/-! # Gluing the last modulus of each finite row -/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile

variable {x : Profile} {m n : ℕ} {a b : ℤ}

variable {N L : ℕ → ℕ}

def last (N L : ℕ → ℕ) (j : ℕ) := 2^(L j)*N j

lemma last_pos (hp : ∀ j, 0 < N j) (L : ℕ → ℕ) (j : ℕ) : 0 < last N L j :=
  mul_pos (by positivity) (hp j)

/-- Enough quantitative control to glue two successive representatives. -/
lemma step {j : ℕ} (hp : ∀ j, 0 < N j)
    (hd : last N L j ∣ last N L (j+1))
    (hw : N j + N (j+1) ≤ 3*last N L j)
    (ha : x.represents (last N L j) a) (hs : 3*a.natAbs < N j)
    (hb : x.represents (last N L (j+1)) b) (ht : 3*b.natAbs < N (j+1)) :
    a = b :=
  short_equal ha hb (last_pos hp L _) (last_pos hp L _) hd (by omega)

theorem avoids.stable (hv : x.avoids N L) (hp : ∀ j, 0 < N j) (he : clears N L)
    (hd : ∀ j, last N L j ∣ last N L (j+1))
    (hw : ∀ j, N j + N (j+1) ≤ 3*last N L j) :
    ∃ a : ℤ, ∀ j, x.represents (last N L j) a := by
  obtain ⟨J,hJ⟩ := hv.strict hp he
  obtain ⟨a,ha,hs⟩ := row_end (hJ J le_rfl)
  have ht (j : ℕ) (hj : J ≤ j) :
      x.represents (last N L j) a ∧ 3*a.natAbs < N j := by
    induction j, hj using Nat.le_induction with
    | base => exact ⟨ha,hs⟩
    | succ j hj ih =>
      obtain ⟨b,hb,hb'⟩ := row_end (hJ (j+1) (by omega))
      rw [step hp (hd j) (hw j) ih.1 ih.2 hb hb']
      exact ⟨hb,hb'⟩
  refine ⟨a,fun j => ?_⟩
  rcases le_total J j with hj|hj
  · exact (ht j hj).1
  · have de : last N L j ∣ last N L J := by
      clear hJ ha hs ht
      induction J, hj using Nat.le_induction with
      | base => exact dvd_refl _
      | succ t _ ih => exact dvd_trans ih (hd t)
    exact ha.down (last_pos hp L _) (last_pos hp L J) de

def cofinal (N : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → ∃ J, ∀ k ≥ J, m ∣ N k

lemma cofinal.clears (hc : cofinal N) (hp : ∀ j, 0 < N j) (L : ℕ → ℕ) :
    clears N L :=
  fun j h _ _ => hc _ (mul_pos (by decide) (mul_pos (by positivity) (hp j)))

theorem global_test (hc : cofinal N) (hp : ∀ j, 0 < N j)
    (hd : ∀ j, last N L j ∣ last N L (j+1))
    (hw : ∀ j, N j + N (j+1) ≤ 3*last N L j) :
    x.avoids N L ↔ ∃! a : ℤ, x.ordinary a := by
  constructor
  · intro hv
    obtain ⟨a,ha⟩ := hv.stable hp (hc.clears hp L) hd hw
    have hh : x.ordinary a := by
      intro m hm
      obtain ⟨J,hJ⟩ := hc m hm
      exact (ha J).down hm (last_pos hp L _) (dvd_trans (hJ J le_rfl) (dvd_mul_left _ _))
    exact ⟨a,hh,fun _ hb => agree_dyadic (x:=x)
      (fun i => hb _ (by positivity)) (fun i => hh _ (by positivity))⟩
  · rintro ⟨a,ha,_⟩
    obtain ⟨J,hJ⟩ := hc (3*a.natAbs+1) (by omega)
    refine ⟨J, fun j hj h _ => ⟨a, ha _ (mul_pos (by positivity) (hp j)),?_⟩⟩
    have hm := Nat.le_of_dvd (hp j) (hJ j hj)
    exact le_trans (by omega : 3*a.natAbs ≤ N j) (Nat.le_mul_of_pos_left _ (by positivity))

end LocalTransfer.Dyadic.Profile
