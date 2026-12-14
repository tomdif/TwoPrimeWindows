# Two-prime windows

**[Log-log theorem](PAIRED.md)** · **[Read the paper](output/pdf/Two_Prime_Windows.pdf)** · [Proof guide](PROOFS.md) · [Lean declarations](TwoPrimeWindows.lean) · [Recorded computations](checks/)

A compatible residue system assigns a remainder to every positive modulus. If one modulus divides another, the larger remainder must reduce to the smaller. Such a system need not come from a single signed integer.

## How many tests force an integer?

At a chosen modulus $q$, ask whether the remainder lies strictly between $q/3$ and $2q/3$. There is a fixed set of moduli such that a system comes from a signed integer **if and only if** only finitely many answers are yes. Counting distinct tests up to $X$, the leading constant is optimal.

$$
N(X)=\log_3 X+O(\log\log X),\qquad
\liminf_{X\to\infty}\frac{N(X)}{\log_3 X}\ge1\quad\text{for every recognizing set.}
$$

The same statement holds for the open interval $(1/s,1-1/s)$ with $\log_s X$ for every integer $s\ge3$. The [two-chain construction](PAIRED.md) uses two digit words. If the tests all miss, the second word has to be a multiple of the first. A nonzero word would have an impossible digit. This allows the available length to double at a bounded extra cost. Lean verifies recognition and the exact order of the surplus for this schedule.

Through $3^{1{,}000{,}000}$ the schedule uses **1,000,497 tests**. Run `python3 -B scripts/paired.py 3 1000000` to reproduce this count. For a small example, `python3 -B scripts/paired.py 3 10 --list` prints the moduli.

[Simultaneous theorem](TwoPrimeWindows/PairedSchedule.lean) · [Proof](PAIRED.md) · [Exact counter](scripts/paired.py) · [Independent checks](checks/paired.txt)

### Can the error be bounded?

**No.** The [second-order theorem](SECOND_ORDER.md) answers the first question on page 37 of the original paper. Every recognizing schedule with summable reciprocals satisfies
$$
                   N(X)-\log_s X\ \longrightarrow\ +\infty .
$$
In particular no schedule works with $\log_s X+O(1)$ tests, since a logarithmic count implies summable reciprocals. If the surplus stays bounded above even on a subsequence and the reciprocals are summable, continuum many nonrational profiles pass **all** tests. The remaining question is how slowly the extra cost can grow.

[Lean proof of divergence and impossibility](TwoPrimeWindows/SecondOrder.lean) · [What is formalized](SECOND_ORDER.md#scope-of-verification) · [Axiom audit](checks/lean.txt)

### When is log-log optimal?

A cut is a tested modulus divisible by every earlier one. If there is a cut in $(X,X^L]$ for every sufficiently large $X$ and some fixed integer $L\ge2$, then

$$
 \liminf_{X\to\infty}\frac{N(X)-\log_s X}{\log\log X}
      \ \ge\ \frac{\log_s(s/(s-1))}{\log L}.
$$

**This order is sharp.** The two-chain schedule meets the condition with $L=2$. The lower bound allows arbitrarily many tests between cuts and requires no summability assumption. The optimal leading coefficient of the surplus is open.

[Proof](POWER_GAPS.md) · [Lean lower bound](TwoPrimeWindows/CostPowerGap.lean) · [Lean matching construction](TwoPrimeWindows/PairedSharp.lean)

### Does a single test have to contain the past?

The [recovery theorem](RECOVERY.md) proves the same lower bound whenever each interval determines even **one** of its tested residues by its right end. Work with a fixed initial congruence isolating an integer on the path of all misses. The proof counts disjoint intervals of recovery. It works without cuts and without a reciprocal-sum hypothesis.

A schedule with $o(\log\log X)$ surplus would have to leave **every** newly tested residue undecided in a proportion tending to one of the bands $(B^{L^i},B^{L^{i+1}}]$, for any fixed integers $B,L\ge2$. Whether such a schedule exists remains open.

[Calculate a prefix and get witnesses](RECOVERY.md#7-computing-the-recovered-moduli) · [Lean recovery inequality](TwoPrimeWindows/CostRecovery.lean) · [Matching example with only finitely many cuts](TwoPrimeWindows/CostNoCuts.lean)

### How much is a partial answer worth?

In the middle-third problem, if the possible displacements from the known integer are all **strictly below $1/5$** of a turn, the counting argument earns the full factor $3/2$ from that test. A regular pentagon explains why the strict inequality matters. At $1/5$ the guaranteed factor drops to $6/5$.

The [partial recovery theorem](PARTIAL.md) gives the full sequence of sharp circle thresholds in every base and shows how the savings multiply across disjoint intervals. It also proves that surplus tends to infinity for every recognizing set on which each positive integer divides every sufficiently late test, even when the reciprocal sum diverges.

[Sharp circle inequality](TwoPrimeWindows/ArcConcentration.lean) · [Calculate the best product](scripts/partial.py) · [Example](PARTIAL.md#1-an-example) · [Checks](checks/partial.txt)

### When is the square root sharp?

At base three, consider a sequence of cuts $P_j$. In each block let $e_j$ count tests outside the list $P_j,P_j/3,P_j/9,\ldots$. If the averages of $e_j^2\log^4(2+e_j)$ stay bounded, the surplus must be at least of order $\sqrt{\log X}$. A construction attains this rate. [Proof](QUADRATIC.md#8-cost-at-cuts) · [Construction](CUTS.md#4-a-construction-attaining-the-rate) · [Lean cut bound](TwoPrimeWindows/CostCuts.lean) · [Lean valuation bound](TwoPrimeWindows/CostValuation.lean)

With only bounded averages of $e_j$, the [finite ternary criterion](TERNARY.md) asks whether all nonzero words in $0,2$ of length $v$ can be detected with $o(v)$ extra multipliers. **Yes.** A [tree of positive sums](TREE.md#1-a-tree-of-positive-sums) needs $O(\sqrt v)$, giving limiting ratio zero. That construction gives the [cube-root surplus](TREE.md) under the average bound. The two-chain construction uses a growing number of tests outside the descending chain. [Small exact optima](checks/cuts.txt)

### How many extra multipliers are necessary?

The [simultaneous return theorem](QUADRATIC.md) determines the exponent of the minimum $E(v)$ in the finite ternary problem.
$$
           \frac{\sqrt v}{\log^2(2v)}\ll E(v)\ll\sqrt v,
          \qquad \lim_{v\to\infty}\frac{\log E(v)}{\log v}=\frac12 .
$$
For a point in $d$ dimensions repeatedly multiplied by integers between $2$ and a fixed bound, a nonempty subset of the first $O(d^2\log^4(2d))$ iterates sums close to zero in every coordinate, for any fixed tolerance. The exponent is sharp already for multiplication by three and strict tolerance $1/3$. [Shorter proof with a cubic bound](RETURNS.md) · [Real versus grid coordinates](RETURNS.md#real-coordinates-and-test-moduli)

**When the average of the $e_j$ stays bounded**, the [lower bound for all such schedules](QUADRATIC.md#8-cost-at-cuts) and the [constructed example](TREE.md) now agree in the power of the logarithm.

| Surplus above $\log_s X$ for a prime power $s\ge3$ | Bound |
|---|---|
| Necessary for every schedule with these cuts | $\Omega((\log X)^{1/3}/(\log\log X)^{4/3})$ |
| Achieved by one fixed schedule | $\Theta((\log X)^{1/3})$ |

The logarithmic gap and the unrestricted optimum remain open. Lean proves the [near-quadratic theorem and the length bound for detectors](TwoPrimeWindows/ReturnTheorem.lean) with an [explicit constant](QUADRATIC.md#an-explicit-version-checked-in-lean). The asymptotic applications at cuts have written proofs.

### How many words return?

Fix any point in $d$ dimensions and multiply it successively by integers from $2$ to $b$. Choose a subset of the first $v$ positions uniformly among all $2^v$ possibilities. For any fixed $r\ge2$, the probability that the sum is strictly within $1/r$ of zero in every coordinate is at least
$$
                       2^{-C_{b,r}d^2\log^4(2d)} .
$$
This lower bound is independent of $v$ and of the starting point. In base three there are examples with proportion $2^{-\Omega(d^2)}$ for every sufficiently large length. [Lean checks](TwoPrimeWindows/ReturnDensity.lean) this count and a stronger conditional result. By fixing at most $O_{b,r}(d^2\log^4(2d))$ digits to zero, one can raise the lower bound to $2^{-(\lceil\log_2(4r)\rceil+6)d}$. The quadratic power is necessary for the number of digits fixed. See [the proof and explicit constants](DENSITY.md#an-explicit-bound-checked-in-lean) and the [extension to independent unequal probabilities](DENSITY.md#6-independent-digits-with-unequal-probabilities).

## Can we choose the positions before seeing the word?

**Yes, even before seeing the target.** On the expanding orbit above, there is one set $P$ of $O_{b,r}(d^2\log^4(2d))$ positions such that any binary word can be changed on $P$ alone to approximate the subset sum of any other word, strictly within $1/r$ in every coordinate. The size bound is independent of word length. The quadratic power of $d$ is necessary.

**The same finite set works at every length.** For a word of length $v$, only correction positions below $v$ are needed. The successful settings can change as the word grows. [All prefixes](COMPLETION.md#7-one-finite-set-for-every-prefix) · [Lean proof](TwoPrimeWindows/ReturnPrefixes.lean) · [Smaller constant with padding](COMPLETION.md#6-the-whole-infinite-orbit)

For one circle, strict radius $1/3$ and positive length $v$, the exact worst-case minimum over all starting points and multiplier sequences from $2,\ldots,b$ is
$$
             1+\min\{\lfloor v/2\rfloor,\lfloor(b+1)/3\rfloor\}.
$$

[Requiring all earlier lengths at once](COMPLETION.md#8-the-exact-prefix-law-on-one-circle) gives the very same sharp formula. For an infinite orbit the exact bound is $1+\lfloor(b+1)/3\rfloor$. A particular orbit can cost more jointly. For doubling from $1/8$, each of the first three lengths can be handled with one position, yet they need two together. [Lean proof of both prefix laws](TwoPrimeWindows/CirclePrefixes.lean)

[Universal completion and the exact scalar law](COMPLETION.md) · [Lean proof of the dimension bound](TwoPrimeWindows/ReturnCompletion.lean) · [Lean proof of the exact formula](TwoPrimeWindows/CircleSharp.lean) · [Exact examples](checks/completion.txt)

## Can we change the orbit after fixing the positions?

**Yes, by splitting the multipliers.** Start with $x_{j+1}=a_jx_j$ on the torus. Pick any divisor $u_j\mid a_j$ at each position, after the correction set has been chosen. Replace $x_j$ by $u_jx_j$. The same $O_{b,r}(d^2\log^4(2d))$ positions work for every list of choices and every prefix.

For example, on a two-prime grid one may choose any of the four corners of each successive diagonal square, independently. [Theorem and proof](FACTORS.md) · [Lean statements](TwoPrimeWindows/FactorPrefixes.lean) · [Exact checks over 7,920 orbits](checks/factors.txt)

### How much does the unknown length cost?

**Every multiplier set pays at least $b-25$ extra positions** on one circle at radius $1/3$ when we must cover all prefixes and each step can reveal either endpoint after we choose the positions. Here $b\ge5$ is the largest multiplier. The [difference is of order $b^2/m$](SCALAR.md#every-scale-from-linear-to-quadratic), where $m$ is the smallest allowed multiplier above two. Even two multipliers can realize every growth exponent between one and two.

With all multipliers from $2$ to $b$, the optimal costs at a specified length and at all lengths satisfy
$$
        F=\frac{2b^2-b}{3}+O(1),\qquad
        H=\frac{35}{48}b^2+O(1),\qquad
        H-F=\frac{b^2}{16}+\frac b3+O(1).
$$
Thus $H/F\to35/32$. For arbitrary allowed sets the [finite inequalities](SCALAR.md#2-uniform-estimates-for-any-multiplier-set) determine $F$ within 13 positions and $H$ within 11. They also cover all divisor choices and signed modular factors. Keeping only the smallest and largest multipliers reduces $F$ by at most 19. For $H$, three multipliers suffice within 22.

[The problem and proof](SCALAR.md) · [Lean comparison](TwoPrimeWindows/FactorGap.lean) · [Calculate the bounds](scripts/costs.py) · [Construct positions](scripts/scalar.py) · [Exact tests](checks/scalar.txt)

### Can we recover the multipliers from the costs?

Given $b$ and the prefix budget, there are at most **66** possible pairs of minimum and maximizing step. [The inverse theorem](SPECTRUM.md) classifies every limiting coefficient and gives the exact smallest separation between distinct rates for every cap on the maximizing step. The decoder uses two binary searches, even for a 101-digit maximum.

The number 66 is sharp for the proved observation intervals. For the true integer costs we prove a separate ambiguity result. At every $b\ge2555$, three consecutive intervals of multipliers ending at $b$ have **identical optimal budgets** $F,H$ and different rates.

[Sharp list bound](TwoPrimeWindows/FactorListSharp.lean) · [Equal optima](TwoPrimeWindows/FactorCoincidence.lean) · [Decoder](scripts/spectrum.py) · [Examples](checks/spectrum.txt)

## How much does one digit of precision buy?

Write the numbers from $1$ to $s^{2h+1}-1$ in base $s\ge3$. Keep those whose middle digit is below $s-1$. Choose coordinates $y_i$ so every retained number $k$ satisfies $\|k y_i\|\ge1/s$ for at least one $i$.

| Denominator | Minimum number of coordinates |
|---|---:|
| $s^{2h+1}$ | exactly $2h+1$ |
| $s^{2h+2}$ | $h+O_s(\log(2+h))$ |
| Arbitrary real coordinates | $h+O_s(\log(2+h))$ |

Thus one extra digit of precision can halve the dimension asymptotically. [Proof for arbitrary marked positions](MARKERS.md) · [Lean theorem](TwoPrimeWindows/MarkedOne.lean) · [Integer checks](checks/marked.txt)

## Can every pair look independent?

Yes, even every proper subfamily can. Take four periodic blocks with fractions $1/101$, $1/103$, $1/107$ and $1/109$. All pairs and triples have fixed counts under arbitrary translations. Sliding just one block gives **every fourfold count from 0 to 101**, with mean one.

The [cycle criterion](PHASES.md) decides invariance by pairwise gcds. Two adjacent phase choices per block suffice to detect any variation. If all the reduced denominators have a prime in common, checking pairs suffices. The [inverse theorem](TwoPrimeWindows/WindowInverse.lean) determines exactly which lists of fractions and common periods can hide a dependence from every proper subfamily.

[Proofs and examples](PHASES.md) · [Lean graph criterion](TwoPrimeWindows/WindowGraph.lean) · [Exact count range](TwoPrimeWindows/WindowCounts.lean) · [Calculator](scripts/phases.py) · [Checks](checks/phases.txt)

### What if the patterns have gaps?

[Arbitrary integer words](WORDS.md) admit a test depending only on the number of primes in the common period $N$. If a joint sum changes with the shifts, **some set of at most $2\omega(N)$ words already shows a change**. This is sharp, even for binary words. At every prime power, pairs suffice.

For odd or cube-free $N\ge2$, the exact binary answer is $\max(2,\omega(N)+t)$, where $t$ counts primes whose squares divide $N$. For other periods we are within one. That extra one can matter. At period 7,290 there are five binary words for which all 30 nonempty proper subfamilies are invariant. The joint count takes precisely **41, 43, 45, 47 and 49**. The [count law](WORDS.md#5-the-extra-test-at-an-even-period) gives every probability.

[Lean upper bound](TwoPrimeWindows/WordBound.lean) · [Fixed periods](TwoPrimeWindows/WordBinary.lean) · [Calculator](scripts/words.py) · [Checks](checks/words.txt)

### What changes with several clocks?

Put 16 slots on a circle, a four-by-four torus or a four-dimensional binary cube. The largest number of patterns that can hide a dependence from every proper subfamily changes from **2 to 4 to 5**.

For $d$ cyclic clocks of orders $p^{e_i}$, let $t$ count those with at least two digits. The [sharp test size](REGISTERS.md) is $d+\max(1,t)$. The upper bound holds for all integer rows. Binary rows attain it with **any** prescribed fractions $k_i/p$ of ones, $1\le k_i<p$. Both directions are proved in Lean.

Testing enough rows and choosing their shifts are different questions. In the binary equality cycle with $t\ge1$, a random translation reveals the dependence with probability exactly $2^{-t}$. When only overlap counts are visible, even adaptive tests can require $2^t$ queries. The [overlap law and search proof](OVERLAP.md) explain why.

[Sharp theorem in Lean](TwoPrimeWindows/RegisterExact.lean) · [Calculator](scripts/registers.py) · [Checks](checks/registers.txt)

## How much information survives?

Test the middle third at $2^h B^j$, for $0\le h\le L$ in every row $j$, with $B\ge2$ even. Eventual avoidance forces a common integer in the base-$B$ system exactly when $3\cdot2^L>B$. When equality holds, **one independent bit per step** survives. In general a nonzero strict interior representative has exactly

$$
1+\left\lfloor\frac{B}{3\cdot2^L}\right\rfloor+\left\lfloor\frac{B-1}{3\cdot2^L}\right\rfloor
$$

continuations. The bit stream can be read from the exact residues even though all the middle-third tests say no. The Lean code proves the [threshold and nonrational examples](TwoPrimeWindows/MiddleHidden.lean), the [branch count](TwoPrimeWindows/Branching.lean), and a [bijection for variable rows with nested terminal moduli](TwoPrimeWindows/RowCoding.lean).

## Two-prime grids

**Seven exceptions.** Divide the least nonnegative residue modulo $2^i3^j$ by that modulus, for every $i,j\ge0$. At least one of the three open thirds of the circle is missed forever **if and only if** the 2-adic and 3-adic components are the same integer from
$$
                 0,\quad \pm1,\quad \pm2,\quad \pm4.
$$
The statement refers only to those two components. A global profile can have arbitrary components at the other primes. [Lean theorem](TwoPrimeWindows/SevenThirds.lean) · [Finite cover](TwoPrimeWindows/SevenCover.lean) · [Stabilization](TwoPrimeWindows/SevenStable.lean)

**Sharp recurrence.** Divide the circle into $r$ equal open cells, omitting endpoints. Consider successive squares of exponents $[n-w,n]^2$ for $2^i p^j$. For every pair of local components that do not represent a common rational, the next table gives the least side $w+1$ that meets all cells infinitely often. The quantifier over pairs is essential.

| Second prime | Cells | Earlier sufficient side | Sharp recurrent side | Smallest side for the uniform multiplier certificate |
|---:|---:|---:|---:|---:|
| 3 | 3 | 5 | **3** | 5 |
| 3 | 4 | 8 | **5** | 8 |
| 5 | 3 | 10 | **6** | 10 |
| 5 | 4 | 10 | **6** | 10 |
| 5 | 5 | 14 | **6** | 13 |

The distinction comes from comparing successive compatible residues. A point that causes one window to fail may have no continuation through many more failures. The [graph computation](scripts/check_recurrent_windows.py) checks all the relevant grid cells and gives explicit lower examples. The [multiplier computation](scripts/check_window_law.py) solves a different uniform implication for every real input. These two tables use proofs with finite integer checks. They are separate from the Lean theorem above.

For every odd $p\ge3$, the answer for **two halves** is
$$
W(p,2)=1+\lceil\log_4 p\rceil .
$$
An eventually unsuccessful rectangle of widths $a,b\ge1$ stays in one half, since neighboring rectangles overlap and endpoints disappear. Reflect to the lower half. For a fixed high $p$-exponent $j$, the $2$-exponents run from $j-a$ to $j+b$. Consecutive doubles have the same least residue, so there is one $0<v_j<(2p)^j/2^{a+1}$ modulo $2^b(2p)^j$. Passing to the next row adds $k\cdot 2^b(2p)^j$, with precisely $0\le k<p/2^{a+b}$ possible. A unique choice forces stabilization. Two or more choices give uncountably many paths, and only countably many can be rational.

For general $r$, [the calculator](scripts/window_size.py) finds the least side using integer intervals and strongly connected components. Run `python3 -B scripts/window_size.py 7 3` to reproduce $W(7,3)=8$. The [expanded table](checks/general_windows.txt) checks 19 pairs of parameters plus all odd factors through 31 for two halves. Time and memory can grow quickly with the inputs.

## How long can a failure last?

For 12 of the 19 sharp squares the largest limiting ratio of successive hit rows equals the exponent of integer approximation after a fixed multiplier. In the others, one run can pass through several different periodic patterns. At $p=11$ with four cells, an approximation exponent of **2** can give a return ratio of **8**. An explicit base-22 expansion has successive hits at rows 511 and 4089.

The [gap law](GAP_LAW.md) determines every possible pair of exponents from the graph and gives the Hausdorff and packing dimensions of each level set. The [graph calculations](checks/gap_structure.txt), [independent residue example](scripts/check_cubic_windows.py) and [Lean proof for rigid strips](TwoPrimeWindows/StripGaps.lean) explain what has been checked.

## What changes for algebraic inputs?

If each local component is algebraic and there is no common rational, every sharp square above succeeds at least
$$
              \gg \frac{(\log N)^{3/2}}{\sqrt{\log\log N}}
$$
times through diagonal row $N$, for all large $N$. The [proof](ALGEBRAIC_RETURNS.md) uses a quantitative Subspace Theorem of Bugeaud and Evertse. It also bounds the number of doubling intervals with few successes in every fixed grid dimension. In two dimensions, deleting $O(N)$ sites from $[0,N]^2$ still leaves an intact successful square for all large $N$.

[The cubic example in Lean](TwoPrimeWindows/Cubic.lean) verifies the grid labels, the unbounded family of failed walks between two successes and the return to the entry cell. The limiting exponents and the algebraic counting theorem have written proofs.

## Checking the mathematics

Use the Lean version in [lean-toolchain](lean-toolchain) and the pinned Mathlib revision in [lake-manifest.json](lake-manifest.json). From the repository root run

```sh
lake exe cache get
python3 -B scripts/check_lean.py
python3 -B scripts/check_all.py
```

The first command fetches the Mathlib build cache on a fresh checkout. The [Lean checker](scripts/check_lean.py) runs `lake build` and `lake env lean TwoPrimeWindows.lean`, checks every axiom query against its declaration and compares the report with [checks/lean.txt](checks/lean.txt). The Python checks require Python 3.9 or newer and the standard library. They use exact arithmetic, with a second direct enumeration for the sharp windows. The runner compares the results with the [recorded checks](checks/).

The Lean proofs also cover the [global test](TwoPrimeWindows/MiddleGlobal.lean), [one test per dyadic interval](TwoPrimeWindows/OnePerInterval.lean), and [four simultaneous readings for all thirds](TwoPrimeWindows/FourReadings.lean). These are mathematical theorems about infinite profiles. A finite transcript alone can always be matched by an ordinary integer.

## Background and scope

This work develops the questions and examples in *Two Primes and the Middle Third*, research note dated 13 December 2026. That note gives the earlier sufficient sizes in the table. The aim here is exact recurrence, classification of exceptions and sparse integer recognition. For context on characterizing subgroups see [Beiglböck, Steineder and Winkler](https://arxiv.org/abs/math/0412447). Here the readings are restricted to normalized remainders and the cost counts distinct moduli. Pages 37 and 38 discuss related work and open questions. No priority claim is made.
