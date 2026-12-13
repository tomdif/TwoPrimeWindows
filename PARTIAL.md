# How much is a partial answer worth?

[Circle theorem](TwoPrimeWindows/ArcConcentration.lean) · [Sharpness](TwoPrimeWindows/ArcPolygon.lean) · [Recovery bound](TwoPrimeWindows/CostGainBound.lean) · [Calculator](scripts/partial.py)

With the middle-third test, knowing that every remaining displacement is **strictly less than a fifth** of the circle gives the same saving in our counting argument as knowing the residue exactly. The fifth is sharp in the underlying circle inequality. A regular pentagon is the first obstruction.

## 1. An example

Take the initial tests $2,4,7,28$, starting at the integer zero with no congruence specified. A miss at $q$ means that the residue is within $q/3$ of a multiple of $q$, endpoints included. Missing at 2 and 4 forces a multiple of four. Of the multiples of four that miss at 28, the residues $0,\pm4,\pm8$ are possible. Missing at 7 removes $\pm4$.

The remaining possibilities modulo 7 are $0,\pm1$. All three occur. **Their distances from zero are at most $1/7<1/5$.** The interval from 7 through 28 therefore earns the full factor $3/2$ from the theorem below. The exact recovery count in this example only gives two such factors, from 2 and 4.

```sh
python3 -B scripts/recovery.py 3 2 4 7 28 --witness 7 28
python3 -B scripts/partial.py 3 2 4 7 28
```

| Selected tests, inclusive | Possible magnitudes at the first test | Factor |
|---|---|---|
| 2 through 2 | 0 | $3/2$ |
| 4 through 4 | 0 | $3/2$ |
| 7 through 28 | 0, 1 | $3/2$ |

The best product is $27/8$. These are finite calculations. The lower bound on the cost of an infinite schedule uses an additional isolation hypothesis.

## 2. A sharp inequality on the circle

Let $s\ge3$, $K\ge1$ be integers. Place any positive weights on finitely many points of a circle of circumference one. Write
$$
                \delta_K=\frac{K}{s(K+1)-1},\qquad \delta_0=0.
$$
Measure distances clockwise. Call a distance small if it is at most $1/s$, including zero.

**Circle theorem.** Either of the following hypotheses suffices.

* Every small distance between occupied points is strictly below $\delta_K$.
* Each closed clockwise arc of length $1/s$ starting at an occupied point contains at most $K$ distinct occupied points.

Then some closed arc of length $1/s$ contains at least the following fraction of the total weight,
$$
                            \boxed{\frac{K}{sK-1}}.                     \tag{1}
$$
The fraction is best possible under either hypothesis. In particular, if all small distances are at most $\delta$ with $\delta_{K-1}\le\delta<\delta_K$, (1) gives the exact best guaranteed fraction. The selected arc can start at an occupied point. In the first case the points it contains lie in an arc of length strictly below $\delta_K$.

| Middle-third case | Small distances at most $\delta$ | Fraction guaranteed | Factor over $1/3$ |
|---|---|---|---|
| $K=1$ | $0\le\delta<1/5$ | $1/2$ | $3/2$ |
| $K=2$ | $1/5\le\delta<1/4$ | $2/5$ | $6/5$ |
| $K=3$ | $1/4\le\delta<3/11$ | $3/8$ | $9/8$ |
| $K=4$ | $3/11\le\delta<2/7$ | $4/11$ | $12/11$ |

### Proof by going around the circle

From each occupied point jump to the first occupied point **strictly beyond** the end of its closed arc of length $1/s$. A jump back to the same point has length one. Follow this map to a cycle. Let $\ell$ be the number of jumps in the cycle and $k$ its number of full turns.

Each jump has length greater than $1/s$, so $\ell\le sk-1$. Use half-open jumps, including the start and omitting the end. They cover each point of the circle exactly $k$ times. The occupied points in one jump are exactly those in the corresponding closed arc. Thus a heaviest such arc contains a fraction at least $k/\ell$. We claim $k\le K$.

Under the first hypothesis, split each jump at the last occupied point before its end. The initial pieces each have length strictly below $\delta_K$. The final pieces are gaps between consecutive occupied points, with distinct right endpoints. Their lengths add to at most one. Hence
$$
                     k-1<\ell\delta_K\le(sk-1)\delta_K .
$$
This is equivalent to $k<K+1$.

Under the second hypothesis, let $n$ count all occupied points. Counting them in the half-open jumps gives $kn\le \ell K\le nK$, as the cycle has distinct starting points. This proves the claim in both cases. Now $k/\ell\ge k/(sk-1)\ge K/(sK-1)$.

For sharpness, take the $sK-1$ equally spaced points with equal weights. Every closed arc of length $1/s$ contains at most $K$ of them. Their largest small distance is $(K-1)/(sK-1)=\delta_{K-1}$. At the excluded endpoint $\delta_K$ use the next polygon, with $s(K+1)-1$ vertices. This also shows exactly where each improvement stops.

The written proof permits arbitrary real positions and positive weights. The [Lean proof](TwoPrimeWindows/ArcConcentration.lean) uses finite grids with weights given by multiplicities. These are precisely the cases used below.

## 3. Charging partial information to a schedule

Use [the recovery setup](RECOVERY.md#1-what-counts-as-recovery). Fix the integer $s\ge3$, the tests $\mathcal Q$, and an integer $a$ missing every test and isolated among such integers by its class modulo $M$. Put $c=s|a|$. Write $N(X)$ for the number of distinct tests through $X$.

For a tested $p\le U$, consider all integers $b\equiv a\bmod M$ missing every test through $U$. Let $D(p,U)$ contain the **magnitudes of their small displacements** at $p$. Explicitly, include $d$ when
$$
              b-a\equiv z\bmod p,\qquad d=|z|,\qquad sd\le p .
$$
The set contains zero. It omits any displacements outside the closed arc. For $a=0$ the condition at $p$ already places every survivor inside the arc.

Use disjoint intervals $(V_i,U_i]\subseteq(0,X]$. Within each choose one tested $p_i$ and an integer $K_i\ge1$. For $D_i=D(p_i,U_i)$ require
$$
 \begin{aligned}
   &sd+c\le p_i &&\text{for all }d\in D_i,\\
   &\# D_i\le K_i  &&\text{or}\qquad \max D_i<\delta_{K_i}p_i .
 \end{aligned}                                                       \tag{2}
$$
The margin in the first line is automatic for $a=0$. With a fixed $K$ and the strict distance condition it holds for all sufficiently large $p$, since $s\delta_K<1$. The margin is needed in the general finite statement.

**Partial recovery theorem.** Define
$$
                  G=\prod_i\frac{sK_i}{sK_i-1}.
$$
For every positive integer $e$,
$$
       \boxed{\displaystyle
        N(X)-\log_s X\ge\log_s G-\frac{\log_s(N(X)+1)}{e}-O(1).}     \tag{3}
$$
The constant is independent of the intervals, their number, the precision parameters $K_i$ and $X$. In each of the following cases we have the stronger bound $GX\le C s^{N(X)}$.

* The reciprocals of the tests are summable.
* Every fixed positive integer divides all sufficiently large tests.
* The initial congruence isolates zero and $a=0$. Here $C=2sM$ works for **every** $X$.

**Interpretation.** Suppose some fixed $K$ works for one test in every sufficiently late interval $(X,X^L]$, with a fixed integer $L\ge2$. Successive intervals give
$$
 \liminf_{X\to\infty}\frac{N(X)-\log_s X}{\log\log X}
         \ \ge\ \frac{\log_s(sK/(sK-1))}{\log L}.
$$
Use (3) for $N(X)\le2\log_s X$ and then let $e$ grow. The other cutoffs give the conclusion directly. The [two-chain construction](PAIRED.md) attains the order for each fixed $K$ because it even recovers a residue in each late square interval. This asserts sharp order for the schedules. The sharp constants in (1) refer to the circle inequality.

Conversely suppose a schedule achieves $N(X)-\log_s X=o(\log\log X)$. Fix integers $B,L\ge2$, an isolating pair, and $K\ge1$. Among the first $n$ intervals $(B^{L^i},B^{L^{i+1}}]$, $0\le i<n$, only $o(n)$ can contain even one tested $p$ satisfying (2) at their right end. For every test in every other sufficiently late interval there must be a surviving integer with
$$
                  \delta_K\le\|(b-a)/p\|\le1/s .
$$
Thus the displacements would have to approach the edges of the miss arc as closely as any fixed tolerance demands. For $a=0$, every such test must also admit more than $K$ distinct magnitudes. The witnesses can depend on the test and on the interval.

## 4. Why (3) holds

Take the [integer shifts in the proof of the recovery bound](RECOVERY.md#3-pricing-disjoint-intervals). They are multiples of a fixed $W$ divisible by $M$ and by the small moduli. First process all ordinary tests. Then process the chosen tests in interval order. When treating $p=p_i$, every other test through $U_i$ has already been handled. Differences $z$ of the remaining shifts therefore make **both** $a+z$ and $a-z$ miss at all those other tests.

Place the remaining shifts on the circle modulo $p$, with multiplicities. Suppose the clockwise distance between two of their phases is $d/p\le1/s$. Choose the sign of their difference to oppose the sign of $a$. This makes $a\pm z$ miss at $p$ as well, since $s|a|\le p$. Thus $d\in D_i$. Either condition in the second line of (2) suffices for the circle theorem. In the list case the distances from a fixed start to distinct points in the arc are distinct.

Retain the shifts in the resulting arc. Their fraction is at least $K_i/(sK_i-1)$. All their distances from the start of the arc are in $D_i$ in units of $1/p$, so the first line of (2) gives the required margin for **every pair**. This is enough to continue the proof. Multiplying the factors and using [the estimate for ordinary tests](RECOVERY.md#4-a-uniform-bound-without-summability) gives (3). Its summable version uses the bounded loss in [Section 3 there](RECOVERY.md#3-pricing-disjoint-intervals).

**Two cases with no loss at ordinary tests.** For $a=0$ use $W=M$ and start with all multiples of $M$ in $[0,X/(2s)]$. At every ordinary test retain a fraction at least $1/s$ by using a most populated half-open arc of length $1/s$. At most one shift remains in the end, by isolation. This gives $GX\le2sM s^{N(X)}$.

For the second case, choose the small cutoff $Y$ so that all later tests are divisible by $c+1$, and take $W=M Y!$ with $Y\ge c+1$. The same half-open arcs give the margin because the distance of two retained shifts in slots and the modulus are both multiples of $c+1$. A positive slack is at least $c+1$. Chosen tests up to $Y$ cost just a fixed factor in the constant.

**Additional consequence.** Under either of these last two hypotheses, if every all-miss profile is ordinary, then $N(X)-\log_s X\to+\infty$, even with divergent reciprocal sum. Indeed each fixed coordinate is eventually recovered, so we can choose arbitrarily many disjoint intervals with exact recovery at large $p$. Each has $K_i=1$. The inequality holds uniformly at every larger cutoff.

## 5. Verification

| Result | Lean source |
|---|---|
| Jump map, permutation and turn count | [ArcCycle](TwoPrimeWindows/ArcCycle.lean) and [ArcTurns](TwoPrimeWindows/ArcTurns.lean) |
| The disjoint final gaps and list bounds | [ArcGap](TwoPrimeWindows/ArcGap.lean) |
| Multiplicities on finite grids and exact polygon bounds | [ArcConcentration](TwoPrimeWindows/ArcConcentration.lean) and [ArcPolygon](TwoPrimeWindows/ArcPolygon.lean) |
| Signed representatives and small displacements | [ArcInteger](TwoPrimeWindows/ArcInteger.lean) and [CostPartial](TwoPrimeWindows/CostPartial.lean) |
| Arbitrary products of savings and the integer form of (3) | [CostGains](TwoPrimeWindows/CostGains.lean) and [CostGainBound](TwoPrimeWindows/CostGainBound.lean) |
| Partial recovery in power intervals | [CostApproximate](TwoPrimeWindows/CostApproximate.lean), `PowerCapture.lower` |
| Additional cases of divergence | [CostCofinal](TwoPrimeWindows/CostCofinal.lean), `cofinal_divergence` and `zero_divergence` |

In the Lean statement `Isolated.gains` the numerator and denominator of $G$ are separate integers. The conclusion is $(GX)^e\le C_e(N(X)+1)s^{eN(X)}$ after clearing denominators. The logarithmic and density consequences above use ordinary limiting arguments.

### Finite calculations

The [optimizer](scripts/partial.py) uses the [finite recovery tables](RECOVERY.md#7-computing-the-recovered-moduli) and exact fractions. For each tested $p\le U$ compute $D(p,U)$ by projecting the independent tables onto the factors needed at $p$. If $J=\max D$ satisfies the margin condition, the least usable $K$ is the smaller of $\#D$ and
$$
                  1+\left\lfloor\frac{(s-1)J}{p-sJ}\right\rfloor .
$$
When $p=sJ$ use the list size alone. This follows by solving $J<\delta_K p$. For each finish $U$, compare the previous best product with the best through $p-1$ times the new factor, for every admissible $p$. This gives the maximum certified product by induction on the last selected interval.

The [checker](scripts/check_partial.py) enumerates 88,542 weighted circles, 800 sharp polygon pairs and all interval families in 1,091 small schedules. It checks 10,550 individual intervals by enumerating full residue periods. The Python calculation and its finite verification are separate from the Lean proof. See the [recorded report](checks/partial.txt) and [axiom audit](checks/lean.txt).
