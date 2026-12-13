module
public import TwoPrimeWindows.DyadicRow

/-!
# The three linked loops in the 22-adic example

Cells are numbered from zero on the 4 * 22^4 grid. The calculation
uses ordinary kernel reduction. The s-dependent run has no upper bound.
-/
@[expose] public section
namespace TwoPrimeWindows.Cubic

def grid : ℕ := 4*22^4

/-- Each inner denominator is the length, in grid cells, of the
    preimage of one quarter by the specified multiplier. -/
def hit (i : ℕ) : Bool :=
  (List.range 4).all fun t =>
    (List.range 5).any fun a =>
      (List.range 5).any fun b =>
        i / (2^(4-a)*11^(4-b)) % 4 == t

def move (i d : ℕ) := (i + grid*d)/22

theorem cell_update {q : ℕ} (hq : 0 < q) (r d : ℕ) :
    grid * (r + d*q) / (22*q) = move (grid*r/q) d := by
  unfold move
  rw [show 22*q=q*22 by ring, ← Nat.div_div_eq_div_mul,
      Nat.mul_add, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ hq]

private theorem divide_grid {a b : ℕ} (ha : a ≤ 4) (hb : b ≤ 4) :
    grid = (2^(4-a)*11^(4-b)) * (4*2^a*11^b) := by
  calc
    grid = 4 * 2^4 * 11^4 := by decide +kernel
    _ = 4 * (2^(4-a)*2^a) * (11^(4-b)*11^b) := by
      rw [← pow_add, ← pow_add, Nat.sub_add_cancel ha,Nat.sub_add_cancel hb]
    _ = _ := by ring

/-- In an open cell this is the actual label of the reading
    2^a * 11^b * r / q with four equal open arcs. -/
theorem cell_label (q r : ℕ) {a b : ℕ} (ha : a ≤ 4) (hb : b ≤ 4) :
    grid*r/q / (2^(4-a)*11^(4-b)) % 4 =
      (4*2^a*11^b*r/q) % 4 := by
  rw [divide_grid ha hb, Nat.div_div_eq_div_mul, Nat.mul_assoc,
    Nat.mul_comm q, Nat.mul_div_mul_left _ _ (by positivity)]

theorem no_endpoint {q r : ℕ} (h : ¬q ∣ grid*r)
    {a b : ℕ} (ha : a ≤ 4) (hb : b ≤ 4) : ¬q ∣ 4*2^a*11^b*r := by
  intro he
  apply h
  rw [divide_grid ha hb, Nat.mul_assoc]
  exact dvd_mul_of_dvd_right he _

theorem no_endpoint_step {q r : ℕ} (h : ¬q ∣ grid*r) (d : ℕ) :
    ¬22*q ∣ grid*(r + d*q) := by
  intro he
  have e := dvd_trans (dvd_mul_left q 22) he
  rw [Nat.mul_add, ← Nat.mul_assoc] at e
  exact h ((Nat.dvd_add_left (dvd_mul_left q (grid*d))).mp e)

theorem entry :
    grid*15973/(22^7) = 6 ∧ ¬22^7 ∣ grid*15973 := by decide +kernel

/-- The second field records whether every cell reached after the starting
    cell has failed. -/
def record (v : ℕ × Bool) (d : ℕ) : ℕ × Bool :=
  let w := move v.1 d
  (w, v.2 && !hit w)

def walk (s : ℕ) : List ℕ :=
  List.replicate s 0 ++ [2] ++ List.replicate (2*s-1) 3 ++ List.replicate (4*s) 7

lemma stick {v u : ℕ × Bool} {d m : ℕ}
    (arrive : (List.replicate m d).foldl record v = u)
    (stay : record u d = u) (n : ℕ) (hn : m ≤ n) :
    (List.replicate n d).foldl record v = u := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [List.replicate_add,List.foldl_append,arrive]
  clear hn
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [List.replicate_succ,List.foldl_cons,stay,ih]

private theorem go₁ : record (6,true) 0 = (0,true) := by decide +kernel
private theorem stay₁ : record (0,true) 0 = (0,true) := by decide +kernel
private theorem edge0 : record (0,true) 2 = (85184,true) := by decide +kernel
private theorem edge1 : record (85184,true) 3 = (131648,true) := by decide +kernel
private theorem edge2 : record (131648,true) 3 = (133760,true) := by decide +kernel
private theorem edge3 : record (133760,true) 3 = (133856,true) := by decide +kernel
private theorem edge4 : record (133856,true) 3 = (133860,true) := by decide +kernel
private theorem edge5 : record (133860,true) 7 = (304228,true) := by decide +kernel
private theorem edge6 : record (304228,true) 7 = (311972,true) := by decide +kernel
private theorem edge7 : record (311972,true) 7 = (312324,true) := by decide +kernel
private theorem edge8 : record (312324,true) 7 = (312340,true) := by decide +kernel
private theorem edge9 : record (312340,true) 7 = (312341,true) := by decide +kernel

private theorem go₂ :
    (List.replicate 4 3).foldl record (record (0,true) 2) = (133860,true) := by
  change [3,3,3,3].foldl record (record (0,true) 2) = _
  rw [edge0,List.foldl_cons,edge1,List.foldl_cons,edge2,
    List.foldl_cons,edge3,List.foldl_cons,edge4,List.foldl_nil]
private theorem stay₂ : record (133860,true) 3 = (133860,true) := by decide +kernel
private theorem go₃ :
    (List.replicate 5 7).foldl record (133860,true) = (312341,true) := by
  change [7,7,7,7,7].foldl record (133860,true) = _
  rw [List.foldl_cons,edge5,List.foldl_cons,edge6,List.foldl_cons,edge7,
      List.foldl_cons,edge8,List.foldl_cons,edge9,List.foldl_nil]
private theorem stay₃ : record (312341,true) 7 = (312341,true) := by decide +kernel

theorem failed_block (s : ℕ) (hs : 7 ≤ s) :
    (walk s).length = 7*s ∧
    hit 6 = true ∧
    (walk s).foldl record (6,true) = (312341,true) ∧
    move 312341 0 = 14197 ∧ hit 14197 = true := by
  have a : 1 ≤ s := by omega
  have b : 4 ≤ 2*s-1 := by omega
  have c : 5 ≤ 4*s := by omega
  have len : (walk s).length = 7*s := by simp [walk]; omega
  refine ⟨len,by decide +kernel,?_,by decide +kernel,by decide +kernel⟩
  have e := stick (m:=1) (d:=0) (v:=(6,true)) go₁ stay₁ _ a
  have f := stick go₂ stay₂ _ b
  have g := stick go₃ stay₃ _ c
  unfold walk
  rw [List.foldl_append,List.foldl_append,List.foldl_append,e,
      List.foldl_cons,List.foldl_nil,f,g]

/-- Reading a whole word in a single division avoids very large
    intermediate numerals in reductions. -/
lemma word_step {q : ℕ} (hq : 0 < q) (i a d : ℕ) :
    move ((i+grid*a)/q) d = (i+grid*(a+d*q))/(q*22) := by
  rw [show i+grid*(a+d*q)= i+grid*a + (grid*d)*q by ring,
      ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ hq]
  rfl

private theorem runSix (i : ℕ) :
    [0,11,1,0,0,0].foldl move i = (i+grid*726)/(22^6) := by
  rw [List.foldl_cons,List.foldl_cons,List.foldl_cons,
      List.foldl_cons,List.foldl_cons,List.foldl_cons,List.foldl_nil]
  rw [show move i 0 = (i+grid*0)/22 from rfl]
  rw [word_step (by decide),word_step (by decide),word_step (by decide),
      word_step (by decide),word_step (by decide)]
  rfl

/-- All initial cells enter cell 6 after these six digits. -/
theorem reset (i : ℕ) (hi : i < grid) :
    [0,11,1,0,0,0].foldl move i = 6 := by
  have hx : i < 22^6 := hi.trans (by decide +kernel)
  rw [runSix, show grid*726=6*(22^6) by decide +kernel,
      Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hx]

end TwoPrimeWindows.Cubic
