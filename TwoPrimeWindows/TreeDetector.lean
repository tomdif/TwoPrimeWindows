module
public import TwoPrimeWindows.TreeSums

/-!
# A small list detecting every nonzero grid point

At length b * 2^j we use at most 2 * 2^j - 1 + l multipliers beyond
the free radix chain, whenever s^b ≤ 2^l.
-/
@[expose] public section
namespace LocalTransfer.Dyadic.Profile.Tree

open Finset
variable {s n k j b v l : ℕ}

def ratio (s v : ℕ) := (s-2)*Radix.sum s v+1

lemma ratio_pos (s v : ℕ) : 0 < ratio s v := Nat.succ_pos _

lemma ratio_id (hs : 3 ≤ s) (v : ℕ) :
    (s-1)*ratio s v = 1+(s-2)*s^v := by
  have he : (s-1)*Radix.sum s v+1=s^v := by
    have hx : ((s:ℤ)-1)*(Radix.sum s v:ℤ)+1=(s:ℤ)^v := by
      rw [Radix.identity]
      ring
    exact_mod_cast (show (((s-1:ℕ):ℤ))*(Radix.sum s v:ℤ)+1=(s:ℤ)^v by
      rw [Int.natCast_sub (by omega),Int.natCast_one]; exact hx)
  unfold ratio
  calc
    _ = 1+(s-2)*((s-1)*Radix.sum s v+1) := by
      rw [show s-1=(s-2)+1 by omega]
      ring
    _ = _ := by rw [he]

/-- The actual list of additional multipliers, before reduction. -/
def extra (s b j l : ℕ) : Finset ℕ :=
  probes s (s^b) (ratio s (b*2^j)) j l

theorem extra_bound (s b j l : ℕ) :
    (extra s b j l).card+1 ≤ 2*2^j+l := probe_bound ..

theorem only_zero (hs : 3 ≤ s)
    (hl : s^b ≤ 2^l) (hv : v=b*2^j) (hn : n=s^v)
    (hk : k < n)
    (hpow : ∀ i < v, ¬Detects s n k (s^i))
    (hmiss : ∀ u ∈ extra s b j l, ¬Detects s n k u) : k = 0 := by
  let B := s^b
  let R := ratio s v
  have hs' : 0 < s := by omega
  have hp : 0 < n := by rw [hn]; positivity
  have hp' : 0 < B := Nat.pow_pos hs'
  have hr : (s-1)*R = 1+(s-2)*n := by rw [hn]; exact ratio_id hs v
  have he : B^(2^j) = n := by unfold B; rw [← pow_mul,← hv,hn]
  have hleaf (i : ℕ) (hi : i < 2^j) : s*phase n k (R*B^i) < (s-1)*n := by
    apply leaf_bound hs hp hr
    unfold B
    rw [← pow_mul]
    apply suffix_dvd hs hn hpow
    rw [hv]
    exact Nat.mul_le_mul_left _ hi.le
  unfold extra at hmiss
  rw [← hv] at hmiss
  obtain ⟨hroot,hdom⟩ := root_bound (R:=R) (B:=B) (j:=j) hs
    (fun u hu => hmiss u (mem_union_left _ hu)) hleaf
  have ht := double_bound (l:=l) hs hroot
    (fun u hu => hmiss u (mem_union_right _ hu))
  have hz : phase n k R = 0 := vanish hp' he fun i hi =>
    (Nat.mul_le_mul hl (hdom i hi)).trans_lt ht
  have hd := suffix_dvd hs hn hpow (Nat.zero_le v)
  rw [pow_zero] at hd
  have eq := divide_phase hs hp hr hd
  rw [Nat.mul_one,hz,Nat.mul_zero] at eq
  simpa [phase,Nat.mod_eq_of_lt hk] using eq.symm

theorem detects_all (hs : 3 ≤ s) (hl : s^b ≤ 2^l)
    (j : ℕ) (hk : 0 < k) (hu : k < s^(b*2^j)) :
    (∃ i < b*2^j, Detects s (s^(b*2^j)) k (s^i)) ∨
    (∃ u ∈ extra s b j l, Detects s (s^(b*2^j)) k u) := by
  by_contra! h
  exact hk.ne' (only_zero hs hl rfl rfl hu h.1 h.2)

end LocalTransfer.Dyadic.Profile.Tree
