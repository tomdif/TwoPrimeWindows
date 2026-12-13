# The price of recovering earlier residues

[Statement in Lean](TwoPrimeWindows/CostRecovery.lean) · [Example with no late cuts](TwoPrimeWindows/CostNoCuts.lean) · [Construction](PAIRED.md) · [Shorter argument with cuts](POWER_GAPS.md)

How soon do negative observations tell us an exact remainder? This gives a condition on the number of tests that works even when no single modulus contains the preceding ones.

**Extension.** [Partial recovery](PARTIAL.md) also prices intervals that restrict the possible displacements while leaving the residue undetermined. A [small example](PARTIAL.md#1-an-example) shows why the strongest intervals can differ under the two rules.

## 1. What counts as recovery?

Fix $s\ge3$ and a set $\mathcal Q$ of distinct positive moduli, with counting function $N(X)$. A miss at $q$ means $\|b/q\|\le1/s$, where the norm means distance to an integer. A profile misses if its residue does. We work with one fixed **initial congruence**.

* Choose an integer $a$ missing every test. Let $M>0$ isolate it, meaning that $a$ is the only **integer** congruent to $a$ modulo $M$ missing every test.
* We say the prefix through $U$ **recovers $p$** if every integer $b\equiv a\bmod M$ missing every test through $U$ satisfies $b\equiv a\bmod p$.

The second condition is finite. It suffices to examine one period, the least common multiple of $M,p$ and all tested moduli through $U$. It is equivalent to testing all compatible profiles with that initial congruence, by taking a representative modulo this period. We only use recovery on the path where every observed test misses.

If every profile missing every test is an integer, an isolated pair $a,M$ exists. For any such pair, each fixed $p$ is eventually recovered by compactness. See [isolation and finite witnesses](TwoPrimeWindows/CostIsolation.lean). These facts alone give no estimate on how soon.

Call $(V,U]$ successful if it contains **at least one** tested $p$ recovered by the prefix through $U$. Let $R(X)$ be the maximum number of disjoint successful intervals in $(0,X]$, with integer endpoints. Earlier observations remain available in each interval. We count disjoint time intervals, not the total number of known residues.

**Example.** Let $s=3$, $a=0$, $M=2$ and take the tests $4,5,10$. The integer $4$ misses through 5, so the prefix has yet to determine the residue modulo 5. An even integer missing at 10 has residue $0,2$ or $8$ there. The test at 5 rules out the last two. Thus $(4,10]$ is successful, although neither 5 nor 10 is a cut. Continuing with every larger modulus gives an isolated pair, since any integer with magnitude at least 6 hits at twice its magnitude.

## 2. The bound

Put $\gamma_s=\log_s(s/(s-1))$. For **every** fixed isolating pair as above and every positive integer $e$,
$$
 N(X)-\log_s X\ \ge\ \gamma_s R(X)
                 -\frac{\log_s(N(X)+1)}{e}-O_{s,a,M,e}(1).            \tag{1}
$$
If the reciprocals of the tests are summable, the logarithmic error in (1) can be omitted, allowing the constant to depend on the schedule.

**Consequences.**

1. For every recognizing set, including sets with divergent reciprocal sum,
$$
      \liminf_{X\to\infty}\frac{N(X)-\log_s X}{\log\log X}\ \ge\ 0.
$$
Indeed for $N(X)\le2\log_s X$ use (1) and let $e$ grow after taking the lower limit. Larger counts satisfy the claim directly.
2. If every sufficiently late interval $(X,X^L]$ is successful for a fixed $L>1$, then
$$
    \boxed{\displaystyle
      \liminf_{X\to\infty}\frac{N(X)-\log_s X}{\log\log X}
              \ \ge\ \frac{\gamma_s}{\log L}.}                        \tag{2}
$$
Here and below $\log$ denotes the natural logarithm. Successive intervals starting at $B$ reach at most $B^{L^j}$ after $j$ steps, giving $R(X)\ge\log\log X/\log L-O(1)$. For nonintegral ends round down and choose $B$ large enough for strict growth. Apply (1) as before. The [example in Section 5](#5-removing-all-late-cuts) attains this order with $L=2$ and only finitely many cuts.
3. Suppose that $N(X)-\log_s X=o(\log\log X)$. For **any** fixed initial pair as above, and any integers $B,L\ge2$, the proportion of successful intervals among the first $n$ bands
$$
                      (B^{L^i},B^{L^{i+1}}],\qquad 0\le i<n,
$$
tends to zero. Indeed their number is at most $R(B^{L^n})=o(n)$ by (1). In each unsuccessful band, for **each** tested modulus there is an integer agreeing with the initial congruence and missing through the end of the band but having the wrong residue at that modulus. Different moduli can need different witnesses. This is a necessary condition for improving the construction.

## 3. Pricing disjoint intervals

Use any $k$ successful intervals ending by $X$ and one recovered test per interval. Fix $c=s|a|$ and a large cutoff $Y\ge4c$, and put $W=M\,Y!$. Discard the at most $Y$ chosen tests at most $Y$, leaving $k'$ tests. Start with the multiples of $W$ in $[0,X/(2s)]$. At ordinary tests $q>Y$ through $X$ (those other than the $k'$ chosen tests), retain candidates with pair differences admitting a representative $z$ satisfying
$$
                              s|z|+c\le q.                            \tag{3}
$$
We estimate their cost in Section 4.

Then process the chosen tests $p$ by increasing interval. For any pair still present, with difference $b$, we have $W\mid b$. At the moment we process $p$, every other test up to the corresponding interval end has been handled. This uses disjointness. At those tests $a\pm b$ both miss, by (3), by equality at the previously chosen tests, or by divisibility for $q\le Y$. If $\|b/p\|\le1/s$, choose a sign so that $a\pm b$ also misses at $p$. Recovery now gives $p\mid b$.

Consequently the different residues of the remaining candidates are strictly more than $1/s$ apart on the circle at $p$. At most $s-1$ fit. Choose a most frequent residue at cost at most $s-1$. Finally at most one candidate remains. Otherwise $a+b$ misses through $X$ and also beyond, by size when $X\ge2Y$. This violates isolation. See [the original selection argument](SECOND_ORDER.md#step-3-as-many-savings-as-desired).

If the ordinary steps cost at most $s$ each times a combined additional factor $D$, we obtain
$$
        X s^{k'}\ \le\ 2sW D\,(s-1)^{k'} s^{N(X)}.                 \tag{4}
$$
Changing $k'$ to $k$ costs at most $s^Y$ in the constant. For summable reciprocals, choose $Y$ with $\sum_{q>Y}c/q\le1/2$ over the test set. A most populated arc of length $(1-c/q)/s$ then gives $D\le2$ by multiplying the retained fractions.

## 4. A uniform bound without summability

Here is the extra argument needed for (1). We will obtain $D^e\ll_{s,a,e}N(X)+1$.

**Use divisibility before paying a loss.** Let $g=\gcd(q,W)$. If $g\ge c$, use a half-open arc of length $1/s$. A most populated such arc keeps a fraction at least $1/s$. For a pair in it there is a representative $z$ with $s|z|<q$. Since $z$ and $q$ are multiples of $g$, the strict gap is at least $g$, proving (3) at full efficiency.

**Count the other moduli.** Let $T$ be the finite set of ordinary tests with $g<c$, and $H_m=\sum_{i=1}^m1/i$. Choose $j\ge8ec^2$, put $B=2^j$ and ensure $Y\ge Bc$ at the outset. For $q\in T$ and $1\le i\le B$,
$$
                         \gcd(iq,W)=i\gcd(q,W).
$$
Indeed $ig\le Bc$ divides $Y!$ and $iq$. Conversely the left side divides $\gcd(iq,iW)=ig$. Thus within each fixed value of $g$, **all the products $iq$ are distinct**. Since a set of $n$ positive integers has reciprocal sum at most $H_n$,
$$
             H_B\sum_{q\in T}\frac1q\le c H_{B|T|}.
$$
Use $1+j/2\le H_{2^j}\le1+j$ by dyadic grouping. Writing $n=\lfloor\log_2(N(X)+1)\rfloor+1$, we have $|T|\le2^n$, and hence
$$
              4e\sum_{q\in T}c/q\le j+n+1.                          \tag{5}
$$
If $c=0$ the set $T$ is empty and the estimate holds directly.

**Group small losses.** Each $c/q$ is at most $1/4$. Accumulate the terms until their sum first exceeds $1/4$, then start the next group. Every group, including the possible remainder, has sum at most $1/2$. Each therefore costs at most a factor two beyond $s$ per test, using the shorter arcs as in Section 3. At most $1+4\sum_{q\in T}c/q$ groups are needed. Thus
$$
                  D^e\le2^{e+j+2}(N(X)+1).
$$
All choices of $Y,W$ preceded the choice of $X$ or the successful intervals. This proves (1) by (4).

## 5. Removing all late cuts

Start with the [two-chain set](PAIRED.md). It has a cut in $(X,X^2]$ for every sufficiently large $X$. For any fixed isolated pair $a,M$, every late cut recovers itself, by [taking the small representative there](CUTS.md#1-what-happens-at-a-cut). Adding tests preserves recovery. We will insert one modulus per squaring of scale, ensuring that every sufficiently late term fails to be a cut. The inserted tests are redundant for recognition.

Choose $C\ge2$ large enough for the cut property above $C$. Write
$$
       G_i=C\,i!,\qquad X_i=B^{2^i},
       \qquad B\ge\max(s,s|a|,3\cdot8!\,C^3).
$$
Since $G_{i+1}\le G_i^2$, we have $3\cdot8!\,G_i^3\le X_i$. At each $i$, abbreviate $G=G_i$ and $X=X_i$. Choose original cuts
$$
                      G<r\le G^2,\qquad X^4<p\le X^8.
$$
Set $D=8!\,r$. Consider the nine candidates
$$
                          m_t=1+D(X+t),\qquad 0\le t\le8 .
$$
These integers are pairwise coprime. A common factor of two divides their difference $D(t-t')$ but is coprime to $D$, and $|t-t'|$ divides $D$. Since each exceeds $X$, their product exceeds $X^8$. Choose one $m$ that does not divide $p$. Insert $q_i=Gm$.

* We have $X<q_i\le X^2$ by the displayed lower bound on $X$. The earlier test $r$ does not divide $q_i$, since it is coprime to $m$ and larger than $G$. This rules out a cut at $q_i$.
* Every original test through $X^4$ divides $p$, so none is a multiple of $q_i$. In particular no original test in $[X_i^2,X_i^4]$ can be a cut of the new set. These intervals cover the tail.
* All added moduli are large enough for $a$ to miss. They preserve eventual divisibility by any fixed integer, since $i!\mid q_i$. They also preserve recognition, since a noninteger already has infinitely many hits and any integer has only finitely many hits among all positive moduli.
* When $X<s^{2^k}$ at most $k$ extra tests occur through $X$. Thus the cost is still $\log_s X+O_s(\log\log X)$, matching (2) in order.

## 6. Verification

The [Lean audit](checks/lean.txt) includes the integer form of (1) for every collection of $k$ disjoint successful intervals through $X$,
$$
           (Xs^k)^e\le K_e\,(N(X)+1)\big((s-1)^k s^{N(X)}\big)^e.
$$
For (2), Lean takes an integer $L\ge2$ and supplies $B\ge2$ and a suitable $k$ with $X<B^{L^{k+1}}$. The logarithmic restatements, the density consequence and the example in Section 1 are written arguments.

| Result | Lean source |
|---|---|
| Recovery intervals, strict savings and the summable bound | [CostReads](TwoPrimeWindows/CostReads.lean) |
| Finite harmonic estimates and the product injection | [CostHarmonic](TwoPrimeWindows/CostHarmonic.lean), [CostDivisors](TwoPrimeWindows/CostDivisors.lean) |
| Exact divisor margin and grouping | [CostPackets](TwoPrimeWindows/CostPackets.lean) |
| Bound on the remaining loss | [CostSubpower](TwoPrimeWindows/CostSubpower.lean) |
| `Isolated.recovery`, `rigid_subpower`, `PowerReads.lower` and `PowerCuts.reads` | [CostRecovery](TwoPrimeWindows/CostRecovery.lean) |
| Removing all late cuts | [CostExtra](TwoPrimeWindows/CostExtra.lean), [CostInsertions](TwoPrimeWindows/CostInsertions.lean), [CostNoCuts](TwoPrimeWindows/CostNoCuts.lean) |

[Proof guide](PROOFS.md) · [Open questions](README.md#how-many-tests-force-an-integer)

## 7. Computing the recovered moduli

The [finite calculator](scripts/recovery.py) accepts any list of positive test moduli. It sorts and deduplicates them. For example, start with the even integers and follow the misses of zero.

```sh
python3 -B scripts/recovery.py 3 4 5 --initial 2 --witness 5
python3 -B scripts/recovery.py 3 4 5 10 --initial 2 --witness 5 8
```

After 4 and 5 the modulus 5 is undecided. Adding 10 forces 5, but 20 is still an alternative to zero modulo 8. An integer printed as an alternative is congruent to the anchor modulo the initial modulus and misses every listed test. If a target is forced, the conclusion holds for all compatible profiles under those hypotheses. The program does not assume or verify isolation on an infinite schedule.

### One divisor for every query

Let $P$ be any positive common multiple of the initial modulus and all tests so far. Form
$$
  D=\gcd\left(\{P\}\cup
    \{0\le v<P : M\mid v,\ a+v\text{ misses the prefix}\}\right).
$$
Then **$p$ is recovered if and only if $p\mid D$**, including targets that have never been tested. The anchor $a$ must miss the prefix. Indeed all valid offsets reduce to the listed ones, and the offset $P$ is itself valid. This argument is checked in [CostKnown](TwoPrimeWindows/CostKnown.lean), `recovers_iff_dvd`.

The column `known` is $D$. The period column uses the least possible common multiple including $M$. The column `cut` only refers to the tests, independently of $M$. The `survivors` column counts valid residues modulo this period.

### Keeping the tables small

Write $b=a+Dy$. Keep conditions on $y$ as tables of allowed residues at pairwise coprime periods $n_i$. Each table contains zero, and its entries together with its period have gcd one. Initially $D=M$ and there are no tables.

1. For a new test $q$, put $g=\gcd(D,q)$. For each integer $z$ with $s|z|\le q$ and $z\equiv a\bmod g$, solve
$$
             (D/g)y\equiv(z-a)/g\bmod(q/g).
$$
The coefficient is invertible. This gives the new table.
2. Combine it with every old table whose period shares a factor with $q/g$. A pair of residues has a common lift exactly when it agrees modulo the gcd of the two periods. The lift is unique modulo their least common multiple.
3. Divide the entries and period of the combined table by their joint gcd $d$, multiply $D$ by $d$, and multiply the entries of every untouched table by the inverse of $d$ modulo its own period. This is the substitution $y=dy'$. Discard a period of one.

The remaining conditions are independent by the Chinese remainder theorem. Every surviving local residue can be combined with zero in all the other tables. Thus any further divisor of the joint period that divides all $y'$ would have to force a common factor in a single table, which was removed in step 3. This proves the invariant on $D$ and explains how to construct witnesses.

In the [independent checks](checks/recovery.txt), 100 prime tests need 25,700 stored rows in total. The number of represented survivors has 236 decimal digits. Some schedules can still require very large individual tables. The `--limit` option bounds the number of entries in any one table, including intermediate joins. Exceeding it stops the calculation.

### Counting disjoint intervals

When the last finish is $V$, take the first $U>V$ for which some tested $p\in(V,U]$ divides the current $D$. Record $(p,U)$ and restart at $V=U$. Any competing first interval ends no earlier. Replacing it by the greedy interval leaves every later interval available. Induction gives an optimum. The reported pair $(p,U)$ denotes the inclusive observation range from $p$ to $U$, equivalently $(p-1,U]$. No finish at a nontest time is needed because the constraints only change at tests.

[CostGreedy](TwoPrimeWindows/CostGreedy.lean) proves the maximum count and the earliest possible last finish. The optimized Python implementation is checked independently against full-period enumeration and dynamic programming on 3,194 finite schedules. See [the checker](scripts/check_recovery.py) and its [recorded output](checks/recovery.txt).
