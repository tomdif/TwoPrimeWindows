module
public import TwoPrimeWindows.TreeDetector

/-!
# Stability of a detected grid point under a signed lift

The strict condition excludes both endpoints. The sign is chosen once
for the input integer, so the grid criterion uses just its left endpoint.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Tree

variable {s n k u v j l b q D T : ℕ} {a y : ℤ}

/-- A residue represented strictly inside the short arc. -/
def Strict (s q : ℕ) (y : ℤ) : Prop :=
  ∃ z : ℤ, (q:ℤ) ∣ y-z ∧ -(q:ℤ) < s*z ∧ s*z < q

lemma Strict.neg (h : Strict s q y) : Strict s q (-y) := by
  obtain ⟨z,hz,hl,hu⟩ := h
  exact ⟨-z,by simpa [sub_eq_add_neg,add_comm] using dvd_neg.mpr hz,by
    rw [mul_neg]
    omega⟩

lemma Strict.congr (h : Strict s q y) (he : (q:ℤ) ∣ y-a) : Strict s q a := by
  obtain ⟨z,hz,hl,hu⟩ := h
  exact ⟨z,by simpa using dvd_sub hz he,hl,hu⟩

private lemma no_wrap {s n a q r z w : ℤ}
    (hs : 3 ≤ s) (hn : 0 < n) (hq : 0 < q) (ha : 0 ≤ a)
    (ht : s*n*a < q) (hl : n ≤ s*r) (hu : s*r < (s-1)*n)
    (h₁ : -q < s*z) (h₂ : s*z < q)
    (he : n*z = n*a+r*q+n*q*w) : False := by
  have hsn := mul_nonneg (mul_nonneg (show 0 ≤ s by omega) hn.le) ha
  have hnq := mul_pos hn hq
  have eq := congrArg (fun x : ℤ => s*x) he
  rcases le_or_gt 0 w with hw|hw
  · have h₃ := mul_le_mul_of_nonneg_right hl hq.le
    have h₄ := mul_lt_mul_of_pos_left h₂ hn
    have h₅ := mul_nonneg (mul_nonneg (show 0 ≤ s by omega) hnq.le) hw
    linarith only [eq,h₃,h₄,h₅,hsn]
  · have h₃ := mul_le_mul_of_nonneg_right (show s*r+1 ≤ (s-1)*n by omega) hq.le
    have h₄ := mul_lt_mul_of_pos_left h₁ hn
    have h₅ := mul_le_mul_of_nonneg_left (show w ≤ -1 by omega)
      (mul_nonneg (show 0 ≤ s by omega) hnq.le)
    linarith only [eq,h₃,h₄,h₅,ht]

lemma perturbation (hs : 3 ≤ s) (hn : 0 < n) (hq : 0 < q)
    (hD : n*D=u*q) (ha : 0 ≤ a) (ht : s*n*a.natAbs < q)
    (h : Strict s q (a+(k:ℤ)*D)) : ¬Detects s n k u := by
  rintro ⟨hl,hu⟩
  obtain ⟨z,⟨w,hw⟩,h₁,h₂⟩ := h
  have hc : (n:ℤ)*D = (u:ℤ)*q := by exact_mod_cast hD
  have he : (phase n k u:ℤ)+n*((u*k/n:ℕ):ℤ) = (u:ℤ)*k := by
    exact_mod_cast Nat.mod_add_div (u*k) n
  have ht' : (s:ℤ)*n*a < q := by
    have h' : (s:ℤ)*n*(a.natAbs:ℤ) < q := by exact_mod_cast ht
    rwa [show (a.natAbs:ℤ) = a by omega] at h'
  apply no_wrap (r:=(phase n k u:ℤ)) (s:=s) (w:=((u*k/n:ℕ):ℤ)-w)
    (by omega) (by omega) (by omega) ha ht' (by exact_mod_cast hl)
    (by rw [← Int.natCast_one, ← Int.natCast_sub (by omega : 1 ≤ s)]; exact_mod_cast hu) h₁ h₂
  linarith only [congrArg (fun x : ℤ => (n:ℤ)*x) hw,
    congrArg (fun x : ℤ => (k:ℤ)*x) hc,congrArg (fun x : ℤ => (q:ℤ)*x) he]

def Checks (s n D : ℕ) (a y : ℤ) (u : ℕ) :=
  ∃ q, 0 < q ∧ n*D = u*q ∧ s*n*a.natAbs < q ∧ Strict s q y

lemma Checks.neg (h : Checks s n D a y u) : Checks s n D (-a) (-y) u := by
  obtain ⟨q,hq,he,ht,hx⟩ := h
  exact ⟨q,hq,he,by simpa using ht,hx.neg⟩

lemma of_checks (hs : 3 ≤ s) (hn : 0 < n)
    (ha : 0 ≤ a) (he : ((n*D:ℕ):ℤ) ∣ y-(a+(k:ℤ)*D))
    (h : Checks s n D a y u) : ¬Detects s n k u := by
  obtain ⟨q,hq,hd,ht,hx⟩ := h
  apply perturbation hs hn hq hd ha ht
  apply hx.congr
  exact dvd_trans (show (q:ℤ) ∣ ((n*D:ℕ):ℤ) by
    rw [hd,Int.natCast_mul]; exact dvd_mul_left _ _) he

private theorem propagate_nonneg (hs : 3 ≤ s)
    (hl : s^b ≤ 2^l) (hv : v=b*2^j) (hn : n=s^v)
    (ha : 0 ≤ a) (hy : (D:ℤ) ∣ y-a)
    (hc : ∀ i < v, Checks s n D a y (s^i))
    (he : ∀ u ∈ extra s b j l, Checks s n D a y u) :
    ((n*D:ℕ):ℤ) ∣ y-a := by
  have hs' : 0 < s := by omega
  have hp : 0 < n := hn.symm ▸ Nat.pow_pos hs'
  have hp' : (0:ℤ) < n := by omega
  obtain ⟨w,hw⟩ := hy
  let k := (w%(n:ℤ)).toNat
  have hk : (k:ℤ) = w%(n:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hp'.ne')
  have hu : k < n := by
    have := Int.emod_lt_of_pos w hp'
    omega
  have hky : ((n*D:ℕ):ℤ) ∣ y-(a+(k:ℤ)*D) := by
    refine ⟨w/(n:ℤ),?_⟩
    rw [hk,Int.emod_def,Int.natCast_mul]
    linarith only [hw]
  have hz := only_zero hs hl hv hn hu
    (fun i hi => of_checks hs hp ha hky (hc i hi))
    (fun u hu => of_checks hs hp ha hky (he u hu))
  simpa [hz] using hky

theorem propagate_grid (hs : 3 ≤ s) (hl : s^b ≤ 2^l)
    (hv : v=b*2^j) (hn : n=s^v) (hy : (D:ℤ) ∣ y-a)
    (hc : ∀ i < v, Checks s n D a y (s^i))
    (he : ∀ u ∈ extra s b j l, Checks s n D a y u) :
    ((n*D:ℕ):ℤ) ∣ y-a := by
  rcases le_or_gt 0 a with ha|ha
  · exact propagate_nonneg hs hl hv hn ha hy hc he
  have hd : (D:ℤ) ∣ -y - -a := by
    convert dvd_neg.mpr hy using 1
    ring
  have ht := propagate_nonneg hs hl hv hn (by omega) hd
    (fun i hi => (hc i hi).neg) (fun u hu => (he u hu).neg)
  rw [show -y - -a = -(y-a) by ring] at ht
  exact dvd_neg.mp ht

end LocalTransfer.Dyadic.Profile.Tree
