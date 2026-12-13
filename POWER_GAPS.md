# The cost of a cut in every power interval

[Construction](PAIRED.md) · [Lower bound in Lean](TwoPrimeWindows/CostPowerGap.lean) · [Matching class in Lean](TwoPrimeWindows/PairedSharp.lean)

Fix $s\ge3$. Test the open interval $(1/s,1-1/s)$ on compatible systems of residues. Let $N(X)$ count distinct tested moduli through $X$. A **cut** is a tested modulus divisible by every test up to that point. At a cut a single residue contains the entire prefix of residues.

**Theorem.** Fix an integer $L\ge2$. Suppose that for every sufficiently large integer $X$ there is a cut in $(X,X^L]$. If all profiles missing every test are signed integers, then
$$
 \boxed{\displaystyle
 \liminf_{X\to\infty}\frac{N(X)-\log_s X}{\log\log X}
 \ \ge\ \frac{\log_s(s/(s-1))}{\log L}.}
$$
Here $\log$ denotes natural logarithm. The [two-chain schedule](PAIRED.md) has this property already with $L=2$, recognizes signed integers even allowing finitely many hits, and has $N(X)=\log_s X+O_s(\log\log X)$. Thus the order is sharp for each such $L$. The constants do not match.

The [earlier cut estimate](CUTS.md#1-what-happens-at-a-cut) counts **every** cut under a summability assumption. Here we are free to select a subsequence. We need no bound on the number of tests between the selected cuts, no moment bound on the shape of the lists, and no summability of reciprocals.

The [recovery theorem](RECOVERY.md) obtains the same asymptotic lower bound under the weaker condition that every late power interval recovers at least one of its tested residues, given a fixed isolating congruence. The proof on this page gives a bounded additive loss for the selected cuts under the growth condition below.

## 1. The more general inequality

Choose any strictly increasing sequence of cuts $P_i$, starting at $i=0$, with
$$
                 (i+2)^2\log P_{i+1}=o(P_i).
$$
Then for some constant $K$, for all sufficiently large $i$ and every $P_i\le X\le P_{i+1}$,
$$
                    Xs^i\le K(s-1)^i s^{N(X)}.                     \tag{1}
$$
The condition permits gaps far larger than powers. If cuts are available in every sufficiently late power interval, choose $P_{i+1}$ in $(P_i,P_i^L]$, starting with $P_0>1$. Since $P_i\mid P_{i+1}$, we have $P_i\ge2^i$, so the growth condition holds. Now
$$
             X\le P_{i+1}\le P_0^{L^{i+1}}.
$$
Substituting the corresponding lower bound for $i$ in (1) proves the theorem. The same written argument works for real $L>1$ in the lower bound.

## 2. How to spend the tests between two cuts

Use [isolation](SECOND_ORDER.md#step-1-an-isolated-integer) to obtain an ordinary integer $a$ missing every test and a positive $M$ such that $a$ is unique in its congruence class modulo $M$ among all such integers. All sufficiently late cuts are multiples of $M$. Indeed, the common kernel of reduction at the tests consists only of zero. Every profile in it would be an integer divisible by unbounded moduli. Compactness therefore forces the congruence modulo $M$ after finitely many tests.

Write
$$
 A=P_i,\quad p=P_{i+1},\quad h=(i+2)^2,\quad c=s|a|,\quad
 r=N(p)-N(A).
$$
Take $i$ so large that $M\mid A$, $A\ge\max(2,c)$ and $p^{hc}\le s^A$. We claim
$$
             (1-1/h)\,s p\ \le\ (s-1)A s^r.                       \tag{2}
$$
If $hcr>A$, then $p\le s^r$ and (2) follows from $(s-1)A\ge s$. This handles long lists, including any that would cost too much in the averaging argument below.

Otherwise, take **all** $p/A$ lifts
$$
                0,A,2A,\ldots,p-A .
$$
Process the $r-1$ tests $q$ strictly between $A$ and $p$. At each test retain the candidates in a most populated arc of length $(1-c/q)/s$ on its residue circle. Averaging over rotations retains at least that fraction. Since $\sum c/q\le cr/A\le1/h$, the retained number is at least
$$
                      (1-1/h)\frac{p}{A s^{r-1}}.
$$
For the difference $z$ of two retained lifts, both $a+z$ and $a-z$ miss every test below $p$. Below and at $A$ use divisibility, and above $A$ use the margin in the arc.

If $\|z/p\|\le1/s$, choose the sign that makes $a\pm z$ miss at $p$ as well. This works by putting the centered representatives on opposite sides of zero. Take the representative $b$ of this signed sum with $|b|\le p/s$. At all earlier tests $b$ has the same residues as the sum, since $p$ is a cut. It misses every later test by size. Also $b\equiv a\bmod M$, so $b=a$. The lifts were equal modulo $p$ and therefore equal.

Distinct retained phases at $p$ are consequently **strictly more** than $1/s$ apart. At most $s-1$ fit around the circle. Together with the lower count this proves (2).

## 3. Interpolation and the bounded loss

Let $A\le X\le p$ and $r'=N(X)-N(A)$. The same argument gives
$$
                         X\le4s A s^{r'}.                           \tag{3}
$$
It is immediate if $X<2A$, or if $hcr'>A$ by the long-list argument. Otherwise start from the multiples of $A$ in $[0,X/(2s)]$ and process all $r'$ tests. At least a fraction $1/(2s^{r'})$ remain. Any two give $a+z$ missing every test, since $|a+z|\le X/s$ for the tests beyond $X$. Isolation leaves at most one candidate, proving (3).

Multiply (2) over consecutive intervals. The only losses beyond the desired factor $(s-1)/s$ per interval have bounded product because
$$
           \prod_{j=0}^{n-1}\left(1-\frac1{(j+2)^2}\right)
                            =\frac{n+2}{2(n+1)}.
$$
This gives (1) at $P_i$. Apply (3) once to get the stated uniform conclusion between cuts.

## 4. Why the construction qualifies

Use the [four lists](PAIRED.md#3-the-four-lists-of-actual-moduli) from $A$ to $B=VA$ to $P=WB$ and on to $T=DuP$. If $A$ is a cut, then $B,P,T$ are cuts. The tests within each of the first two lists divide its end. Those within the last two divide $T$. The intermediate point $Y$ need not be a cut. We have
$$
          B\le A^2,\qquad P\le B^2,\qquad T\le P^2
$$
since $V\le D\le A$, $W\le2D\le B$, and $Du\le D^2\le P$. Thus the next cut after any interior cutoff is at most its square.

The [opening list](PAIRED.md#4-the-schedule-and-its-restart) of cycle $i$ also ends at a cut. It multiplies the preceding end by $2^{\ell c_0+i}2(i+1)$, where $c_0$ is the initial word length. The previous end for $i\ge1$ is at least $s^{c_0 2^{2^{i-1}}}$, so this jump also stays within the square for all sufficiently large $i$. Looking only at full cycles would miss the required frequency of cuts.

## 5. Verification

The Lean statements use positive integer moduli and avoid logarithms in the conclusion. The growth hypothesis `Moderate` asks that for every natural $c$ we eventually have $P_{i+1}^{(i+2)^2 c}\le s^{P_i}$. The lower bound for power intervals uses integer $L$ and records both $X<B^{L^{i+1}}$ and (1) for a suitable $i$.

| Step | Checked source |
|---|---|
| Whole period and strict separation | [CostPeriod](TwoPrimeWindows/CostPeriod.lean) |
| End and intermediate estimates (2), (3) | [CostInterval](TwoPrimeWindows/CostInterval.lean) |
| Product and (1) | [CostTelescope](TwoPrimeWindows/CostTelescope.lean), `CutSeries.bounded_loss` |
| Selecting cuts under the power bound | [CostPowerGap](TwoPrimeWindows/CostPowerGap.lean), `PowerCuts.lower` |
| Composing local cut bounds | [PairedCuts](TwoPrimeWindows/PairedCuts.lean), [PairedBlock](TwoPrimeWindows/PairedBlock.lean), [PairedRun](TwoPrimeWindows/PairedRun.lean), [PairedCycle](TwoPrimeWindows/PairedCycle.lean) |
| One schedule with recognition, cuts and the upper bound | [PairedSharp](TwoPrimeWindows/PairedSharp.lean), `power_schedule` |

[Lean audit](checks/lean.txt) · [Proof guide](PROOFS.md)
