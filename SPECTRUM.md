# What can the optimal costs tell us about the multipliers?

[Problem and forward bounds](SCALAR.md) · [Decoder](scripts/spectrum.py) · [Exact examples](checks/spectrum.txt) · [Lean theorem map](#7-verification)

Suppose we know the largest multiplier $b$ and the cost of correcting a binary sum on the circle. Can we recover the smaller multipliers?

* **One budget gives a bounded list.** At most 66 different pairs of minimum and maximizing step can produce any one prefix budget. The bound is independent of $b$. The decoder finds the candidates with two binary searches.
* **A second budget improves resolution.** If the maximizing step is at most $T$, the scale of $b$ needed to distinguish the rates from the proved intervals drops from $T^{3/2}$ to $T$. We give the exact thresholds.
* **Even exact costs can coincide.** For every $b\ge2555$, three consecutive intervals of multipliers ending at $b$ have exactly the same two integer optima and three different rates.

The distinction between the first and third results matters. We prove that 66 candidates can fit the same **error intervals**, even with integer readings for both budgets. The exact optima are known to coincide in groups of at least three. The largest possible group of truly equal optima is open here.

## 1. The two readings

Start anywhere on the circle and multiply at each step by an element of a finite set $\mathcal A\subseteq\{2,\ldots,b\}$ containing $b\ge5$. Choose a set of positions before an adversary selects an endpoint of each step. Given any binary target word and any prescribed bits off the chosen positions, fill the chosen positions so that the two circle sums differ by less than $1/3$ modulo one. The [full definition](SCALAR.md#1-the-order-of-choices) also allows divisors or signed modular factors.

$F$ is the smallest uniform budget of positions for a length given in advance. For $H$ the same positions must work at every prefix length. We may use different splitting rules for the two costs. Let $l=\min\mathcal A$, $\rho=l/(l-1)$ and define
$$
 v(l,h)=\frac{l(h-2)}{(l-1)h(h+1)+l},\qquad
 c(l,h)=2+v(l,h).
$$
Take any $h\in\mathcal A$ maximizing $v(l,h)$. The pair $p=(l,h)$ gives the predictions
$$
 F_0(p)=\frac{2(b^2-b)}3+\frac{b}{3(l-1)},\qquad
 H_0(p)=(2+v(p))\frac{b^2}3.
$$
We call the following the **observation intervals**. The [forward theorem](SCALAR.md#2-uniform-estimates-for-any-multiplier-set) puts the true costs inside them.
$$
             F_0-7 < x\le F_0+13,\qquad |y-H_0|\le11.              \tag{1}
$$
The inverse results concern every reading satisfying (1). In particular they apply when $x=F$ and $y=H$.

## 2. Which rates can occur?

The following is the complete list as the maximum varies.

| Minimum $l$ | Possible maximizing steps $h$ |
|---|---|
| 2 | All $h\ge3$ |
| 3 | 3 through 9 |
| 4 | 4 or 5 |
| $l\ge5$ | Only $l$ |

For $u<k$, $v(l,u)\ge v(l,k)$ exactly when $(u-2)(k-2)\ge8$. A tie needs product eight and $l=2$. Comparing $h$ with the minimum gives the list. Conversely, any listed pair works with $\{l,h,b\}$ whenever $b\ge\max(10,h)$, since $(h-2)(b-2)\ge8$ if $h<b$. At a smaller fixed maximum it suffices to test $h\le b$ and $v(l,h)\ge v(l,b)$.

There are exactly **three** groups of equal values among distinct pairs.

| Value of $v$ | All pairs giving this value |
|---:|---|
| $2/11$ | $(2,4),(2,6)$ |
| $1/7$ | $(2,3),(2,10),(3,5)$ |
| $1/9$ | $(3,3),(6,6)$ |

The separation proof in Section 3 rules out any other equality. Write `key` for the operation of replacing each pair in the table by the first representative of its row. Other pairs are unchanged.

### All limits

Allow the sets, the two rules and the maximizing steps to vary with $b\to\infty$. The quantities
$$
         3H/b^2-2\qquad\text{and}\qquad 3(H-F)/b^2
$$
have the same limits whenever either converges. The possible limits are exactly zero and the positive rational values $v(p)$ in the list. More precisely,

* convergence to zero is equivalent to $h\to\infty$,
* convergence to a positive number is equivalent to `key` eventually being constant.

Indeed both quantities differ from $v(p)$ by at most $20/b$. We have $1/3\le h v(p)\le2$. A positive limit bounds $h$, leaving finitely many possibilities, so the value is eventually constant. Every fixed pair can be realized along a sequence $b\to\infty$, and the singletons $\{b\}$ give zero. See [FactorLimits](TwoPrimeWindows/FactorLimits.lean) and [FactorLimitSet](TwoPrimeWindows/FactorLimitSet.lean).

## 3. The exact minimum separation

Let $s(T)$ be the least positive difference of rates from the list with $h\le T$. This is also the minimum for a given $b\ge\max(10,T)$.

| Cap $T$ | $s(T)$ | A closest pair of entries |
|---:|---:|---|
| 3 | $2/63$ | $(2,3),(3,3)$ |
| 4 | $1/301$ | $(2,3),(3,4)$ |
| 5 | $1/376$ | $(4,5),(4,4)$ |
| 6–11 | $2/1247$ | $(3,4),(3,6)$ |
| 12 | $4/3713$ | $(4,5),(2,12)$ |
| 13–15 | $1/2300$ | $(5,5),(2,13)$ |
| 16–48 | $1/6713$ | $(2,16),(7,7)$ |
| $T\ge49$ | $a_N$, where $N=\lfloor(T-1)/2\rfloor$ | $(2,2N+1),(N,N)$ |

The last row uses
$$
               a_m=\frac{8m+8}{m^2(4m^2+6m+4)}.
$$
In particular $s(T)\sim16/T^3$.

**Proof.** The two long families are
$$
        E_k=v(2,k)=\frac{2(k-2)}{k^2+k+2},\qquad
        D_m=v(m,m)=\frac{m-2}{m^2}.
$$
Put aside $E_k$ with $k\ge17$ and $D_m$ with $m\ge8$. The remaining 26 pairs have 22 distinct values. A [finite kernel calculation](TwoPrimeWindows/FactorCatalogue.lean) compares them by clearing denominators in the formula for $v$. It checks the three groups of equalities and the first seven separation bounds, using $1/6713$ for this finite part at all caps from 16 on. The least value there is $5/49$. Every value put aside is at most $15/154$, giving a difference greater than $2/1247$ across the boundary. Such a comparison only occurs for $T\ge8$.

Both remaining sequences decrease strictly. For $k\ge17,\ m\ge8$, subtracting successive terms gives
$$
 E_k-E_{k+1}\ge\frac{1}{(k+1)^2},\qquad
 D_m-D_{m+1}\ge\frac{1}{2(m+1)^2}.
$$
For a comparison between families use
$$
\begin{aligned}
 E_{2m}-D_m&=\frac{2m^2+2m+4}{m^2(4m^2+2m+2)}\ge\frac1{2m^2},\\
 E_{2m+1}-D_m&=a_m>0,\\
 D_m-E_{2m+2}&=\frac{2m^2-12m-16}{m^2(4m^2+10m+8)}>0.
\end{aligned}
$$
The third difference is at least $1/(2(2m+2)^2)$ for $m\ge10$ and exceeds $1/6713$ at 8 and 9. Monotonicity now handles every $k$. These inequalities also prove that all coincident values are in the finite part.

Only the pairs $E_{2m+1},D_m$ can be closer than both the finite bound and $1/(2T^2)$. Their separation $a_m$ decreases. It satisfies $a_{23}>1/6713>a_{24}$. Through $T=48$, $1/(2T^2)$ is at least the corresponding tabulated minimum. Starting at 49,
$$
              a_N\le2/N^3\le1/(2T^2)
$$
by $T\le2N+2$ and $N\ge24$. The displayed pairs attain the bounds.

## 4. Resolution with one or two observations

**Prefix cost only.** Suppose $3\le T\le b$ and $b\ge10$. A real reading $y$ with $|y-H_0|\le e$ always determines the rate among pairs with $h\le T$ exactly when
$$
                              6e<b^2s(T).
$$
Indeed the centers differ by at least $b^2s(T)/3$ when the rates differ. Conversely the midpoint of the closest two centers witnesses failure if the inequality is reversed or is an equality. Use $e=11$ for the actual prefix budget.

**Both costs.** Suppose $9\le T\le b$ and $b\ge666$. Two real observations satisfying (1) always determine the minimum and the rate exactly when
$$
               66 < b^2 d(T),\qquad
               d(T)=D_{T-1}-D_T
                    =\frac{T^2-5T+2}{(T-1)^2 T^2}.
$$
This allows the two ties involving a common minimum of two.

**Proof.** Two overlapping fixed-length intervals have centers differing by less than 20. If two minima differ and the smaller is at most three, their $\rho$ values differ by at least $1/6$. That moves the centers apart by at least $b/18$, excluding overlap. This eliminates every comparison between the two long families and every equality of rates at different minima.

Overlapping prefix intervals require a rate difference at most $66/b^2<1/6713$. This disposes of unequal rates involving the finite list. In the remaining families, consecutive diagonal differences decrease for indices at least eight, with
$$
                 \frac{1}{2T^2}\le d(T)\le\frac{1}{T^2}.
$$
These inequalities and monotonicity follow by clearing denominators. For example, to compare $d(T)$ with $d(T+1)$, substitute $T=9+u$ and expand the numerator in $u\ge0$. The doubled sequence has consecutive differences at least $1/T^2$ for indices below $T$ in this range. Thus the strict inequality suffices.

If $b^2 d(T)\le66$, take the entries $(T-1,T-1)$ and $(T,T)$. Their prefix intervals contain a common midpoint. Also $b\le12T$, so the two fixed-length centers differ by
$$
                      \frac{b}{3(T-2)(T-1)}\le1 .
$$
They have a common fixed-length reading as well. This proves necessity for the interval model.

The thresholds for $e=11$ are asymptotic to $b=\sqrt{66/16}\,T^{3/2}$ with one reading and $b=\sqrt{66}\,T$ with two. For example at $b=1000$ the first ambiguous caps are 65 and 122. Overlap of real intervals does not by itself establish equality of integer optima.

## 5. A list of at most 66 entries, with no cap beyond the maximum

Take one prefix reading $y$ in (1). For all compatible entries, the numbers $b^2v(p)$ lie in one interval of length 66. Count **entries**, including both choices of $h$ in case of a tie. Use a different partition from Section 3.

| Part | Entries |
|---|---|
| $C$ | $l=2,3$ with $3\le h\le9$, or $l=4$ with $h=4,5$ |
| $A$ | $(2,k)$ with $10\le k\le b$ |
| $B$ | $(m,m)$ with $5\le m\le b$ |

There are at most 16 entries from $C$. For $A$ and $B$ use the following strict inequalities.
$$
\begin{aligned}
 (i+33)^2(E_i-E_{i+33}) &>66 &&(i\ge10),\\
 (i+d)^2(D_i-D_{i+d}) &>d &&(i\ge5,\ d\ge33),\\
 (i+47)^2(D_i-D_{i+47}) &>66 &&(5\le i\le97).
\end{aligned}
$$
For the first two, clear denominators and expand in $i-10$ or in $i-5,d-33$, respectively. For the last, the numerator after subtraction is $-19i^2+2021i-4418$, positive by concavity and the endpoint values. Since the families decrease and $b$ bounds their indices, there are at most 33 entries from $A$, at most 66 from $B$, and at most 47 from $B$ if $b\le144$.

If $b\le31$, even the total size of the three parts is at most $16+22+27$. For $b\ge32$, if any entry from $C$ fits, its value is at least $1/9$. An entry from $B$ with $m\ge22$ has value at most $1/22$, impossible since $32^2(1/9-1/22)>66$. This leaves at most $16+33+17=66$ entries.

Suppose $C$ contributes nothing. It remains to consider an entry from $A$ and at least 34 entries from $B$. Choose two fitting diagonal indices $i,j$ with $j\ge i+33$. The second strict inequality gives
$$
        b^2(D_i-D_j)\le66,\qquad
        (i+33)^2(D_i-D_j)>33.
$$
Thus $2b<3j$ and $b^2D_j<3b/2$. Every fitting $k$ from $A$ satisfies
$$
             2b-6<b^2E_b\le b^2E_k<66+3b/2.
$$
This implies $b<144$. Also $E_k\ge2/(k+4)$ for $k\ge10$, which forces $k>b-19$. Indeed
$2b^2-(66+3b/2)(b-15)>0$ for every real $b$. At most 19 entries from $A$ and 47 from $B$ remain.

### Sharpness even with two integer readings

For every $b\ge5000$ choose $w\in\{5,6,7\}$ so $2b^2+b+w-2$ is divisible by three. Set
$$
     x=\left\lceil\frac{2(b^2-b)}3\right\rceil,\qquad
     y=\frac{2b^2+b+w-2}{3}+11 .
$$
All 66 diagonal entries with $m=b-s,\ w\le s\le w+65$ fit both observations. To check this, $b/(3(m-1))\le1$ handles $x$, and
$$
 b^2D_m=b+s-2+\frac{s(s-4)}m-\frac{2s^2}{m^2}.
$$
The two final terms together lie between zero and one since $5\le s\le72$ and $m\ge4928$. Hence $0\le H_0-(y-11)\le22$. Each entry is realized by the two multipliers $\{m,b\}$. The endpoints in (1) allow no smaller uniform list.

## 6. What actually coincides?

The following two results concern the exact optimal integer budgets. They do not require computing a particular optimum.

### Three different rates, one pair of costs

Fix a rule for each cost. For $i\ge0$ write
$$
        A_i=\{b-i,\ldots,b\},\qquad P_i=F(A_i)+H(A_i).
$$
Consider $0\le i\le n+1$ with $5(n+1)\le b,\ b\ge10$. Inclusion makes both optima nondecreasing in $i$. The minimum $b-i$ is a maximizing step. Its fixed-length center moves by at most one, so the integer budget $F$ moves by at most 20. The prefix center moves by at most $5i/12$, since
$$
 \frac{b^2}{3}(D_{b-i}-D_b)
 \le \frac{b^2}3\left(\frac1{b-i}-\frac1b\right)
 \le \frac{5i}{12}.
$$
We conclude $P_{n+1}-P_0\le5(n+1)/12+42$. Count starting indices $0\le i<n$ with $P_i=P_{i+2}$, writing $L$ for their number. Each failure contributes at least one to the telescoping sum
$$
 n-L\le\sum_{i=0}^{n-1}(P_{i+2}-P_i)
        =P_n+P_{n+1}-P_0-P_1\le2(P_{n+1}-P_0).
$$
Hence $n\le6L+509$. Taking $n=\lfloor b/5\rfloor-1$ gives
$$
                          30L\ge b-2554.
$$
In particular for $b\ge2555$ even $n=510$ guarantees a triple. On such a triple both costs are separately constant, by monotonicity. The three rates are strictly increasing, and any set between $A_i$ and $A_{i+2}$ has those same two exact costs. This argument locates a range containing a triple. It does not give its starting index.

### Optional multipliers preserving all six costs

Take $b\ge5$ and $r=\lfloor(b-4)/124\rfloor$. There exist disjoint sets $C,D\subseteq\{2,\ldots,b\}$ with $\{2,5,b\}\subseteq C$ and $|D|=r$ such that every one of the $2^r$ sets
$$
                       C\cup U,\qquad U\subseteq D
$$
has exactly the same six budgets, counting $F,H$ for each of the three rules.

In fact the sum of all six budgets is monotone. Between the mandatory set $\{2,5,b\}$ and the full set it increases by at most $3(19+22)=123$. Arrange $124r$ optional elements into 124 groups of $r$ elements and add one group at a time. Some group causes no increase. Take that group as $D$ and the set immediately before it as $C$. Monotonicity of every term gives the assertion. The [Lean proof](TwoPrimeWindows/FactorOptional.lean) includes a general version for any monotone integer function of a finite subset.

## 7. Verification

From the repository root run

```sh
python3 -B scripts/spectrum.py 1000 --cap 100
python3 -B scripts/spectrum.py 100 --prefix 7292 --fixed 6640
python3 -B scripts/spectrum.py 5000 --example
python3 -B scripts/check_spectrum.py
```

The second query returns only $(2,5)$. The example inputs are readings, with no claim that they are exact optima. The third query gives 66 minima from 4928 through 4993. The [decoder](scripts/spectrum.py) scans 16 small entries and uses binary search on each decreasing family. It takes $O(\log b)$ rational comparisons plus a bounded output cost. This counts operations, with the bit size of the inputs still affecting running time.

The [independent checks](scripts/check_spectrum.py) enumerate multiplier sets through maximum 14, sort all rate values up to cap 240, compare direct scans with the decoder, test the first ambiguous caps, and reproduce 66 candidates at maxima up to $10^{100}$. See [recorded results](checks/spectrum.txt). The infinite claims are proved in Lean.

All declarations below are in `TwoPrimeWindows.Returns.Factor.Scalar.Price`.

| Result | Main declarations | Source |
|---|---|---|
| Possible pairs and realizations | `admitted_iff`, `realizes` | [Modes](TwoPrimeWindows/FactorModes.lean) |
| All limits | `gap_alternatives`, `excess_iff_gap`, `gap_limits` | [Limits](TwoPrimeWindows/FactorLimits.lean), [LimitSet](TwoPrimeWindows/FactorLimitSet.lean) |
| Finite comparisons and the two families | `table_ok`, `exact_near`, `compare_entries` | [Catalogue](TwoPrimeWindows/FactorCatalogue.lean), [Tail](TwoPrimeWindows/FactorTail.lean), [Isolation](TwoPrimeWindows/FactorIsolation.lean) |
| Equalities and exact minimum | `value_eq_iff`, `distinct`, `closest` | [Spacing](TwoPrimeWindows/FactorSpacing.lean) |
| One observation | `resolution_iff`, `prefix_inverse` | [Resolution](TwoPrimeWindows/FactorResolution.lean) |
| Two observations | `joint_resolution_iff`, `joint_inverse` | [Diagonal](TwoPrimeWindows/FactorDiagonal.lean), [Joint](TwoPrimeWindows/FactorJoint.lean), [Decoding](TwoPrimeWindows/FactorDecoding.lean) |
| Sharp list bound | `at_most_66`, `sharp_66`, `common_budget` | [Spread](TwoPrimeWindows/FactorSpread.lean), [Lists](TwoPrimeWindows/FactorLists.lean), [ListBound](TwoPrimeWindows/FactorListBound.lean), [ListSharp](TwoPrimeWindows/FactorListSharp.lean) |
| Actual coincidences | `many_equal`, `exact_coincidence`, `optional_letters` | [Bands](TwoPrimeWindows/FactorBands.lean), [Coincidence](TwoPrimeWindows/FactorCoincidence.lean), [Optional](TwoPrimeWindows/FactorOptional.lean) |
