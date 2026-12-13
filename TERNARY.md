# A finite criterion for beating the square root

[Cut bounds](CUTS.md) · [Exact search](scripts/check_cuts.py) · [Recorded output](checks/cuts.txt)

Here $s=3$. We study schedules admitting cuts $P_0<P_1<\cdots$ with
$$
                    \sum_{j=1}^n e(P_{j-1},P_j)=O(n),                  \tag{1}
$$
where $e(A,p)$ is the number of tests between the cuts, excluding all $p/3^i$. A cut is a tested modulus divisible by every earlier one. Condition (1) only asks for a bounded average number of extra tests per block. It is weaker than the hypothesis in the [square-root theorem](CUTS.md#three-results).

## The finite problem

Write $n=3^v$, $v\ge1$. A positive integer multiplier $u<n$ **detects** $k$ when
$$
                 \frac{uk\bmod n}{n}\ \in [1/3,2/3).
$$
The half-open convention is intentional. It describes which grid points enter the open middle third under a sufficiently small positive perturbation.

Let $E(v)$ be the smallest number of multipliers needed to detect every nonzero $v$-digit ternary word using only $0,2$. Equivalently, give the multipliers $1,3,\ldots,3^{v-1}$ for free and ask how many extra ones detect all $1\le k<n$. Indeed the free multipliers detect exactly the words with a digit $1$.

**Theorem.** The limit $\eta=\lim_{v\to\infty}E(v)/v$ exists. The following are equivalent.

1. $\eta=0$.
2. There is a recognizing schedule satisfying (1) and
$$
                         N(X)=\log_3 X+o(\sqrt{\log X}).
$$
3. Some recognizing schedule satisfying (1) has
$$
             \liminf_{X\to\infty}\frac{N(X)-\log_3 X}{\sqrt{\log X}}=0 .
$$

**Resolved by a direct construction.** The [tree of positive sums](TREE.md#1-a-tree-of-positive-sums) gives $E(v)=O(\sqrt v)$, hence $\eta=0$. The [specific supply of divisors](TREE.md#3-the-schedule) gives an even better rate for the schedule than the general conversion below. We retain the equivalence because it explains the two directions of the relationship, including the constraint on every pair of late cuts.

**Exponent determined.** The [near-quadratic return theorem](QUADRATIC.md) shows $E(v)\gg\sqrt v/\log^2(2v)$. Thus $\log E(v)/\log v\to1/2$. The [exact comparisons](RETURNS.md#real-coordinates-and-test-moduli) separate the real and grid versions of the problem.

## First bounds and subadditivity

For all $v,w\ge1$,
$$
       \lceil\log_3(v+1)\rceil\le E(v)\le v,\qquad
       E(v+w)\le E(v)+E(w).
$$
For the lower bound put the $v+1$ integers $3^i-1$, $0\le i\le v$, into three half-open cells according to each tested phase. Every forward difference is a nonzero $0,2$ word. Two points in the same cells have differences strictly closer than $1/3$ to zero in every coordinate, contradicting detection. For the upper bound use $2\cdot3^i$, $0\le i<v$. If the lowest nonzero digit is in position $j$ counting from zero, the multiplier $2\cdot3^{v-1-j}$ gives phase $1/3$.

For subadditivity multiply the $v$-word detectors by $3^w$. They catch all words with a nonzero digit in the lowest $v$ positions. On multiples of $3^v$, the $w$-word detectors apply unchanged. Subadditivity gives $\eta=\inf_v E(v)/v$ by division with remainder.

## From a schedule to a finite cover

As in the [cut proof](CUTS.md#2-the-obstruction-to-acquiring-powers), choose a nonnegative isolated integer $a$ and its isolating modulus $M$. For every sufficiently late pair of cuts $A<p$ we claim
$$
          A3^v\mid p,\quad v\ge1\qquad\Longrightarrow\qquad
                         E(v)\le e(A,p).                               \tag{2}
$$
The choice of how late is uniform in $v$. Take $M\mid A$, $A>3a$, and $3^b\mid A$ with $3^b>3a$.

Write $D=p/3^v$, so $A\mid D$. Each integer $a+kD$, $1\le k<3^v$, agrees with $a$ at $A$. It must fail a test $q\in(A,p]$. Otherwise the cut argument would force $p\mid kD$. Since $q\mid p$, the phase at this test is
$$
                      \frac{k(p/q)}{3^v}+\frac{a}{q}\pmod1.
$$
The test cannot divide $D$. Therefore $g=\gcd(D,q)\ge 3^b$, as the exponent of three in $q$ exceeds its exponent in $D$. The unperturbed phase is a multiple of $g/q$. If it is strictly below $1/3$, its gap to $1/3$ is at least $g/(3q)>a/q$. A phase at or above $2/3$ cannot enter the middle third by adding $0\le a/q<1/3$. Hence the multiplier $p/q$, reduced modulo $3^v$, detects $k$. For a $0,2$ word only an extra test can do this. This proves (2).

If $\eta>0$, then at successive cuts the increment in the exponent of three is at most $e(P_{j-1},P_j)/\eta$ by (2). Condition (1) gives $\operatorname{ord}_3(P_j)=O(j)$. The block sizes are $O(j)$. Since $P_j\ge2^j$, reciprocal summability follows. The [cut-rate proof](CUTS.md#3-from-the-two-bounds-to-a-square-root) now gives a positive lower bound on the normalized surplus. This proves $3\Rightarrow1$.

## From finite covers to a schedule

Assume $\eta=0$. We construct the schedule in stages $j=1,2,\ldots$. All choices of moduli are fixed in advance. A stage has $L=2^j$ main blocks. Choose
$$
         v=\lfloor\sqrt L\rfloor,\qquad t=E(v),\qquad
         U\subset\{1,\ldots,3^v-1\},\qquad \#U=t,
$$
where $U$ is a minimum cover, found by finite search. Thus $1\le t\le v$ and $v/t\to\infty$. The construction also works with any choice $v=v_j\ge1$ for which $vt=O(L)$ and $v/t\to\infty$.

### Preparing the divisors

Begin with the tested modulus $P=2$. Thereafter $P$ denotes the last cut reached. At the start of a stage set
$$
        F=j\,3^{v+1}\prod_{u\in U}u,\qquad h=\lceil\log_2 F\rceil-1 .
$$
Starting at the previous end $P$, append
$$
      2P,4P,\ldots,2^h P,\qquad FP,2FP,\ldots,2^h FP=A .
$$
These are increasing since $1<F/2^h\le2$. The final endpoint $A$ is a multiple of all earlier tests and every $u\in U$. The cost is $O(v(t+1)+\log(j+1))=O(L)$. We count $A$ as a cut and put $P=A$.

### Two kinds of blocks

For $\ell=1,\ldots,L$, put $r=\lceil\ell/t\rceil$.

- If $\ell=1,1+t,1+2t,\ldots$, first set $T=3^vP$ and test
$$
              T/u,\qquad u\in U\cup\{1,3,\ldots,3^{v-1}\}.
$$
All terms lie in $(P,T]$, are integral and divide $T$. Count $T$ as a cut and replace $P$ by $T$. This block has $v+t$ tests, of which $t$ are extra.
- At every $\ell$, take $d=rv+1$, $R_d=(3^d+1)/2$, $B=R_dP$. Test $B/3^i$, $0\le i<d$. The current $P$ is a multiple of $3^{rv}A$ because there have been $r$ blocks of the first kind. The smallest new modulus is greater than $P$. Count $B$ as a cut and replace $P$ by $B$. No extra tests are used in this block.

Within each list the tests are taken in increasing order. After $L$ main blocks the next stage begins at the latest $P$. Every test during a stage is a multiple of the preceding stage's end. For the first kind of block, dividing by $u\in U$ only uses factors supplied in $F$. For the main blocks, dividing by $3^i$ only uses powers supplied by the blocks of the first kind. Since $F$ contains $j$, every fixed positive modulus divides every sufficiently late test.

### Proof of recognition

Suppose a profile has only finitely many positive tests. After a finite prefix every tested phase is strictly closer than $1/3$ to zero, by the endpoint argument in [the construction with cuts](CUTS.md#4-a-construction-attaining-the-rate).

Start at a sufficiently late stage. During its second preparatory list one integer $a$ represents the profile throughout by the doubling argument. In particular $|a|<FP/3$ with $P$ the preceding stage's end. Since $2^h\ge F/2\ge3^v$, this yields
$$
                              |a|<A/3^{v+1}.                            \tag{3}
$$

Suppose now that $a$ represents the profile at $P$ before a block of the first kind. At $T=3^vP$ it has a lift $a+kP$, $0\le k<3^v$. If $a<0$, negate the profile and use the opposite lift index modulo $3^v$. Strict avoidance is unchanged. If the index is nonzero, some tested multiplier detects it. Its phase before perturbation belongs to $[1/3,2/3)$ and is on the $3^v$-grid. The perturbation is nonnegative and strictly less than $3^{-v}$ by (3), since each new modulus exceeds $P\ge A$. The perturbed phase therefore belongs to $[1/3,2/3)$, contrary to strict avoidance. This forces the zero index even when $a=0$.

In the $r$-th group, the input $P$ for the main block is at least $3^{rv}A$. Hence $|a|<P/3^d$. The [block lemma](OPTIMAL_SAMPLING.md#the-block-lemma) propagates $a$ to $B$. Induction carries this one integer through the stage.

At the next preparation the first list preserves $a$ from the preceding end $P$ through $2^hP$. The second list gives a representative $a'$ of size less than $FP/3\le2\cdot2^hP/3$. Both represent the profile modulo $2^h P$, and their sizes sum to less than $2^h P$. Thus $a'=a$. The new form of (3) holds and the induction continues. Since the cuts eventually contain every fixed divisor, the profile is ordinary.

### Counting all intermediate moduli

Each stage contributes $O(L)$ extra tests. The preparation costs $O(L)$, and the first kind of block contributes $\lceil L/t\rceil t\le L+t=O(L)$. Each completed stage has at least $L$ cuts. Even at the beginning of a new stage the preceding one has supplied $L/2$ cuts. This proves (1) at every cut.

The surplus $N(X)-\log_3 X$ changes by $O(L)$ during the stage, uniformly over intermediate $X$. The preparation has $O(L)$ terms and logarithmic length $O(L)$. In a block of the first kind the powers of three alone give exactly $v$ steps of ratio three. The extra $t$ tests change the surplus by at most $t$. In a main block the first ratio lies in $(3/2,2]$ and all later ratios equal three. The error within that block is bounded by an absolute constant, regardless of $d$. Summing and using geometric growth of the $L$'s gives an accumulated $O(L)$ bound.

On the other hand the increase in $\log_3 P$ during a completed stage is at least
$$
         \sum_{\ell=1}^L (d_\ell-1)
         =v\sum_{\ell=1}^L\lceil\ell/t\rceil
         \ge \frac{vL^2}{2t}.
$$
For $X$ in the current stage apply this to the preceding one. Its $v/t$ tends to infinity. Hence $\log X/L^2\to\infty$, proving $1\Rightarrow2$. The implication $2\Rightarrow3$ is immediate.

**Conditional rate.** If $E(v)=O(v^\theta)$ with $0<\theta<1$, one can take $v=\lfloor L^{1/(1+\theta)}\rfloor$, giving surplus $O((\log X)^{(1+\theta)/(3+\theta)})$. This follows from the same two estimates with $vt=O(L)$.

## Exact small cases

| $v$ | Nonzero words | $E(v)$ | One minimum set of extra multipliers |
|---:|---:|---:|---|
| 1 | 1 | 1 | 2 |
| 2 | 3 | 2 | 2, 5 |
| 3 | 7 | 3 | 5, 2, 14 |
| 4 | 15 | 3 | 14, 47, 62 |
| 5 | 31 | 4 | 41, 14, 141, 197 |
| 6 | 63 | 4 | 122, 425, 141, 521 |

The checker forms the mask of every multiplier and rules out a cover with one fewer test. It chooses one uncovered word and tries every mask detecting it. Every valid cover must contain such a mask. This proves $\eta\le2/3$ by subadditivity. These cases give no positive lower bound for $\eta$.

The problem **without a prescribed chain** is different. At $n=81$, the minimum is six multipliers for all nonzero residues, for example $1,41,20,8,35,50$. At least one unit is needed to detect $27$. Multiplying every coefficient by its inverse permutes the inputs, so one may fix $1$. The checker exhausts the $\binom{79}{4}=1{,}502{,}501$ remaining five-set choices. In contrast, retaining the four chain multipliers requires three additional ones.

The equivalence and rate are written arguments. The [Python checker](scripts/check_cuts.py) verifies the two finite searches, tests the signed perturbation at lifted moduli and checks finite stages of the construction. It uses no floating point. The [Lean valuation theorem](TwoPrimeWindows/CostValuation.lean) formalizes the more general lower bound in the preceding note.
