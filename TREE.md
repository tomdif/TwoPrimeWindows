# Recognition with cube-root overhead

[Definitions and first construction](OPTIMAL_SAMPLING.md) · [Lower bound](SECOND_ORDER.md) · [Finite criterion](TERNARY.md) · [Checker](scripts/check_tree.py)

## Theorem

Let $s\ge3$ be an integer. There is an explicit set $\mathcal Q$ of distinct positive moduli with the following properties.

1. A compatible residue system comes from a signed integer if and only if just finitely many tested phases lie in $(1/s,1-1/s)$.
2. Every positive integer divides every sufficiently late modulus.
3. Writing $N(X)=\#\{q\in\mathcal Q:q\le X\}$, the cost of this schedule satisfies
$$
                 \boxed{\displaystyle
                   N(X)=\log_s X+\Theta_s((\log X)^{1/3}).}
$$

The upper bound improves the earlier square-root construction. With two long chains we can now reduce the surplus to [order $\log\log X$](PAIRED.md), outside the bounded-average regime considered below. The matching lower bound is for **this** schedule. For unrestricted schedules the impossibility of bounded surplus is known from the [second-order theorem](SECOND_ORDER.md). We do not know the optimal order in that generality.

The proof has two parts. A list of $O_s(\sqrt v)$ extra multipliers detects every nonzero word of length $v$ made of the two extreme digits. The divisors needed to realize those multipliers as actual moduli can be supplied by earlier tests at small extra cost. This second point matters because a multiplier and a test at a reciprocal integer are different objects.

**How far is the finite theorem from optimal?** The [reverse bound](QUADRATIC.md) requires at least order $\sqrt v/\log^2(2v)$ extra multipliers. It also forces the cube-root exponent for surplus, up to logarithmic factors, under a bounded average of extra tests in prime power bases.

## 1. A tree of positive sums

In this section take $m=2^j$ for an integer $j\ge0$, $b\ge1$, $B=s^b$, $v=bm$, $n=B^m$. Write
$$
           R_d=s^d-\frac{s^d-1}{s-1}
               =\frac{(s-2)s^d+1}{s-1},\qquad
           \ell=\lceil\log_2 B\rceil .
$$
Say a multiplier $u$ detects an index $0\le k<n$ if $\{ku/n\}\in[1/s,1-1/s)$, with braces denoting fractional part. This half-open condition is used only for indices on a grid. The actual test for the schedule is open at both ends.

**Finite theorem.** Give the multipliers $1,s,\ldots,s^{v-1}$ for free. There is a list of $2m-1+\ell$ further multipliers which, together with those powers, detects every $1\le k<n$. The multipliers need not be reduced modulo $n$.

**Why the digits help.** The free tests catch exactly those indices having a digit other than $0,s-1$ in base $s$, since each test moves one digit to the front. For the remaining words put $y=k/((s-1)n)$. The number $k/(s-1)$ is an integer with digits $0,1$. The identity
$$
                        (s-1)R_v=1+(s-2)n
$$
gives $\{R_vk/n\}=y$. Each of the $m$ numbers $x_i=\{B^i y\}$, $0\le i<m$, is strictly less than $1/(s-1)$.

**The tests.** Put $Z_0=1$ and define
$$
                  Z_{t+1}=Z_t\big(1+(s-2)B^{2^t}\big).
$$
Use these two lists of extra multipliers.
$$
 \begin{aligned}
          R_v Z_t B^i &\quad (0\le t\le j,\ 0\le i<m,\ 2^t\mid i),\\
          R_v Z_j 2^h &\quad (1\le h\le\ell).
 \end{aligned}                                                       \tag{1}
$$
There are $m+m/2+\cdots+1=2m-1$ entries on the first line.

Suppose they all miss. Each leaf $x_i$ must be below $1/s$, because $1/(s-1)<1-1/s$. Two child phases $x,x'$ below $1/s$ combine into the parent phase
$$
                         x+(s-2)x'<1-1/s .
$$
There is no wrap around the circle. By the parent test this sum must also be below $1/s$. Both children are bounded by the sum. The parent multiplier in (1) is exactly the left multiplier plus $s-2$ times the right one. Induction gives a root phase $z<1/s$ dominating every $x_i$.

Successive doublings in the second line also cannot wrap. If the previous value is below $1/s$, its double is strictly below $2/s\le1-1/s$. Missing all those tests gives $2^\ell z<1/s$, so each $x_i<1/B$. Hence all the base-$B$ digits of $y$ are zero. As $ny$ is an integer, $y=0$, proving the theorem.

For $s=3$ this gives $E(v)=O(\sqrt v)$ in the [ternary problem](TERNARY.md). For arbitrary $v$, take $m$ the least power of two at least $\sqrt v$, and $b=\lceil v/m\rceil$. A detector for length $bm$ works at length $v$ by multiplying the input by $3^{bm-v}$, then reducing the multipliers modulo $3^v$ and dropping zeros. Thus the limiting ratio is zero.

**Motivation and credit.** The block decomposition was prompted by [Cosmin Pohoata's discussion of missing-digit differences](https://pohoatza.wordpress.com/2021/09/07/difference-sets-without-integers-missing-digits/), where a fixed digit sum is used to construct large difference-avoiding sets. Here the tree of sums enforces a condition using individual multipliers. The cyclic packing of size $R_d$ with multipliers $1,s,\ldots,s^{d-1}$ occurs in [Sven Polak's thesis, Theorems 9.3.1 and 9.3.3](https://arxiv.org/pdf/2005.02945#page=126). We give the perturbation argument needed for compatible systems below. We make no claim of priority.

## 2. Two ways to lift an integer representative

The phase of a profile $x$ at $q$ is $t_q(x)$, its remainder in $\{0,\ldots,q-1\}$ divided by $q$. If $u\mid T$, then $t_{T/u}(x)=\{u t_T(x)\}$. An integer represents $x$ at $q$ if it has the same residue as $x$ there.

### Ordinary block of length $d$

Given a tested end $P$ with $s^{d-1}\mid P$, set $D=R_d P$. Test the $d$ moduli $D/s^i$, $0\le i<d$. These lie above $P$, since $s^{d-1}<R_d\le s^d$.

Suppose $a$ represents $x$ at $P$, $|a|<P/s^d$, and all $d$ tests miss the open interval. Then $a$ represents $x$ at $D$.

Indeed, let $t=t_D(x)$, $H=s^d$, $S=(H-1)/(s-1)$. The $d$ successive phases under multiplication by $s$ allow
$$
           Ht=(s-1)u+z,\qquad 0\le u\le S,\quad u\in\mathbb Z,\quad 0\le z\le1 .
$$
At each step use digit $0$ or $s-1$, allowing a remainder of one at an endpoint. Consequently
$$
             R_dt=(s-2)u+\frac{u+R_d z}{H}.
$$
The numerator $V=u+R_d z$ lies between $u$ and $H-(S-u)$. Since $R_dt\equiv a/P\bmod1$, either $V<1$ or $H-V<1$. In the first case $u=0$ and $R_dt=a/P$. In the second $u=S$ and $R_dt=R_d+a/P$, using $(s-2)S+1=R_d$. Thus $a$ propagates.

### Extension that supplies $v$ new powers of $s$

From now on take $b=m=2^j$, $j\ge1$, so $v=b^2$. Put
$$
              W=2^\ell R_v Z_j,\qquad
              Z_j=(s-1)^j\prod_{t=0}^{j-1}R_{b2^t}.                   \tag{2}
$$
Every multiplier $u$ in (1) divides $nW$, because $B^i\mid n$ and $Z_t\mid Z_j$. Every such $u$ is at most $W$. In fact $Z_j/Z_t\ge B^{m-2^t}$, and the largest permitted $i$ on level $t$ is $m-2^t$. Also
$$
                       W<2(s-1)^j n^2<n^3,                           \tag{3}
$$
by $2^\ell<2B$, $R_v\le n$, $Z_j\le(s-1)^j n/B$ and $2(s-1)^j<s^{4^j}$.

Suppose $P$ is a multiple of $n^2 W$. First form the ordinary block of length $d=2v+1$, ending at $D=R_d P$. Set $T=nD$. Take the union of the following tests.
$$
                     T/s^i\quad(0\le i\le3v),\qquad
                     T/u\quad(u\text{ in (1)}).                       \tag{4}
$$
The terms with $v\le i\le3v$ are the ordinary block just described. All tests are integral, divide $T$, and lie in $(P,T]$. For the extra tests the last inequality follows from $T/P=nR_d>n^3>W$. We count distinct terms just once, in increasing order.

Let $a$ represent $x$ at $P$, $|a|<P/s^d$. Suppose every test has distance **strictly** less than $1/s$ to zero. The ordinary block propagates $a$ to $D$. Negate the profile and representative if needed so $a\ge0$. At $T$ the lift has the form $a+kD$, $0\le k<n$. The phase for a multiplier $u$ has the form
$$
                        \left\{\frac{ku}{n}+\frac{a}{T/u}\right\}.
$$
If $k\ne0$, Section 1 detects $k$ by one of the multipliers in (4). Its unperturbed phase is on the $n$-grid in $[1/s,1-1/s)$, so its distance below the upper endpoint is at least $1/n$. Since $0\le a/(T/u)<1/n$, this contradicts strict avoidance, even if the phase remains at the lower endpoint. Thus $k=0$ and $a$ represents $x$ at $T$. The gain in divisibility is the factor $n=s^v$.

## 3. The schedule

Start with the single test at $s^8$. At stage $j=1,2,\ldots$ let $P_0$ be the preceding end. The parameters $b=2^j,\ v=b^2,\ B=s^b,\ n=s^v,\ \ell=\lceil\log_2 B\rceil$ belong to this stage only. The incoming invariant is
$$
                               (j-1)!\, n^2\mid P_0 .
$$

**Preparation.** Write $F=sj(s-1)^j$, $t=\lceil\log_2 F\rceil-1$, $h=\ell+j+3$. Test
$$
       2P_0,\ldots,2^tP_0,\qquad
       FP_0,2FP_0,\ldots,2^hFP_0=A .
$$
Here $2^t<F\le2^{t+1}$ and $1\le t\le h$, since $F\le j s^{j+1}\le jB$. These lists increase and every term divides $A$.

**Supply of divisors.** Starting from $A$ run ordinary blocks of lengths
$$
                            b,\,2b,\,4b,\,\ldots,\,2^j b=v.
$$
Each starts at the preceding end. The new end is exactly
$$
     L=A\prod_{t'=0}^{j}R_{b2^{t'}}
       =8b\,s j\, P_0\,W .                                          \tag{5}
$$
This uses $2^j=b$ and (2). In particular $n^2 W\mid L$.

**Extensions and final blocks.** Starting from $L$, run six extensions (4), always using the most recent end as $P$. Then run $b$ ordinary blocks of length $2v+1$. This completes the stage.

All earlier moduli divide each end just reached. The six extensions multiply the end by $n^6$ in addition to their $R_d$ factors. The stage ends at a multiple of $j!\, n^8$. As the next value of $n$ is $n^4$, this proves the invariant by induction. Every term in stage $j$ is a multiple of $(j-1)!$. In the ordinary blocks, the $s$-power denominators require at most $n^2$ from the incoming invariant. For the extra tests use $u\mid nW$, $T=nR_dP$ and the full factor $W$ in (5). This proves the claimed eventual divisibility.

## 4. Recognition

Suppose only finitely many readings hit the open interval. Eventually all readings have distance **strictly** less than $1/s$ to zero. If an endpoint occurs at $q$, an endpoint at any multiple of $sq$ is impossible, since the latter reduces to zero modulo $q$. Eventually every modulus is such a multiple.

Start at a sufficiently late stage. On the second preparatory list the same integer $a$ represents $x$ throughout. Indeed, at consecutive doubles $m,2m$ the two small representatives differ by a multiple of $m$ of size less than $3m/s\le m$. In particular
$$
                 |a|<FP_0/s=A/(s\,2^h)\le A/(8s\,2^j B).
$$
Before the supply block of length $2^i b$, $0\le i\le j$, the current end $P$ satisfies
$$
          P\ge A\,s^{b(2^i-1)}/2^i ,
$$
because $R_d\ge s^d/2$. Hence $|a|<P/s^{2^i b}$ and the ordinary block applies. After the last one
$$
        L\ge A\,s^{2v-b}/2^{j+1},
        \qquad |a|<L/s^{2v+1} .
$$
This suffices for all the extensions and final ordinary blocks.

At the next stage $a$ propagates from $P_0$ along the first preparatory list by doubling. The second list has a common representative $a'$ with $|a'|<FP_0/s\le 2\cdot2^tP_0/s$. Since $2^tP_0\mid A$, both integers represent $x$ modulo $2^tP_0$. The sum of their magnitudes is less than $3\cdot2^tP_0/s\le2^tP_0$, so they are equal. This repeats forever. The ends contain every fixed divisor eventually, proving $x=a$. Conversely an ordinary integer has only finitely many hits by the size bound at large moduli.

## 5. Cost at every scale

The surplus is the number of tests through $X$ minus $\log_s X$. The following bounds control its change at intermediate cutoffs as well as at the ends.

- The preparation uses $O_s(b)$ tests and increases the logarithm by $O_s(b)$.
- An ordinary block starts with a ratio in $(1,s]$ from the previous end and then uses ratios exactly $s$. Its surplus changes by $O(1)$ uniformly in its length.
- An extension has the same property for its main list, with at most $2b-1+\ell=O_s(b)$ further entries anywhere inside that range.

The stage has $j+1$ supply blocks, six extensions and $b$ final blocks. Thus it changes the surplus by $O_s(b)$, and all previous stages do so in total by geometric summation. The final blocks alone increase the logarithm by at least $2vb=2b^3$. The whole stage increases it by $O_s(b^3)$. For $X$ in stage $j\ge2$ the preceding stage supplies the lower comparison, giving $\log X=\Theta_s(b^3)$. This proves the upper bound.

There is a direct matching lower bound for this schedule. Follow only the preparation and the main lists in increasing order. All jumps have ratio at most $s$. In an ordinary block the first ratio even satisfies
$$
       \frac{R_d}{s^{d-1}}\le s-1
$$
since $s^d-R_d=1+s+\cdots+s^{d-1}\ge s^{d-1}$. For an extension the same calculation applies with $d=2v+1$ because the extra factor $s^v$ cancels from the first ratio. If $k$ such smaller jumps are complete by $X\ge s^8$, multiplication of the ratios, allowing one final incomplete jump, gives
$$
             X\le s^8 s^{N(X)}\left(\frac{s-1}{s}\right)^k .
$$
Here the initial $s^8$ is itself one counted test. For $X$ in stage $j\ge2$ the preceding stage alone gives $k\ge b/2$. This proves the lower bound.

Every final block also ends at a [cut](CUTS.md), so the [cut rate](CUTS.md#1-what-happens-at-a-cut) gives a second proof. The chosen ends have a bounded **average** number of extra tests per block. Each stage contributes $O_s(b)$ of them and already has $\Omega(b)$ earlier ends. For $s=3$ this realizes the improved side of the [finite criterion](TERNARY.md).

## Verification

### What Lean proves

| Claim | Formal statement or module |
|---|---|
| Undetected suffixes are divisible by $s-1$ | [TreeGrid](TwoPrimeWindows/TreeGrid.lean), `suffix_dvd` |
| Weighted sums stay small and dominate their leaves | [TreeSums](TwoPrimeWindows/TreeSums.lean), `root_bound` and `double_bound` |
| The list detects every nonzero index and has the stated size bound | [TreeDetector](TwoPrimeWindows/TreeDetector.lean), `detects_all` and `extra_bound` |
| The ordinary block propagates a signed representative | [TreeLift](TwoPrimeWindows/TreeLift.lean), `propagate` |
| All required factors are supplied and the unreduced multipliers fit | [TreeSupply](TwoPrimeWindows/TreeSupply.lean), `supply_identity`, `extra_divisor` and `stock_lt` |
| Detection survives the perturbation | [TreePerturbation](TwoPrimeWindows/TreePerturbation.lean), `propagate_grid` |
| All actual moduli of an extension lie in the block with the specified divisibility | [TreeBlocks](TwoPrimeWindows/TreeBlocks.lean) and [TreeExtension](TwoPrimeWindows/TreeExtension.lean), `extension_segment` |
| Strict avoidance propagates the same integer across the extension | [TreeExtension](TwoPrimeWindows/TreeExtension.lean), `extension_carry` |
| Counts at every cutoff, including inside an extension | [TreeBudget](TwoPrimeWindows/TreeBudget.lean), `Budget.append` and `extension_budget` |
| Repetition, preparation and transfer between stages | [TreeRuns](TwoPrimeWindows/TreeRuns.lean), [TreePrepare](TwoPrimeWindows/TreePrepare.lean), [TreeFinish](TwoPrimeWindows/TreeFinish.lean) and [TreeStage](TwoPrimeWindows/TreeStage.lean), `make_stage` |
| Construction on all scales, endpoint removal and recognition | [TreeSchedule](TwoPrimeWindows/TreeSchedule.lean), `exists_schedule`, `eventually_strict` and `Schedule.recognition` |
| All-cutoff bound and combined existence theorem | [TreeCost](TwoPrimeWindows/TreeCost.lean), `Schedule.price` and `cube_root_schedule` |
| Accumulating the smaller jumps | [TreeWalk](TwoPrimeWindows/TreeWalk.lean) and [TreePath](TwoPrimeWindows/TreePath.lean), `Walk.gain` and `usable.route` |
| Matching lower bound and simultaneous theorem | [TreeLower](TwoPrimeWindows/TreeLower.lean), `Schedule.lower` and `cube_root_two_sided` |

These results are in the namespace `LocalTransfer.Dyadic.Profile.Tree`. See the [root audit](TwoPrimeWindows.lean) and [its recorded output](checks/lean.txt).

**Exact formal upper bound.** One fixed set of positive moduli works for all profiles and all cutoffs. For integers $X\ge1$ and $k\ge0$ it satisfies
$$
                     X<s^{k^3}\quad\Longrightarrow\quad
                     s^{N(X)}\le X\,s^{128sk}.
$$
Take $k=1+\lfloor(\log_s X)^{1/3}\rfloor$. This gives the stated upper bound. The explicit constant is convenient for verification and is not optimized.

**Exact formal lower bound.** For that same set and every $X\ge s^8$ there is an integer $k$ satisfying both
$$
              X<s^{512s k^3},\qquad
              s^k X\le(s-1)^k s^{N(X)+9}.
$$
Thus $N(X)-\log_s X>\log_s(s/(s-1))\,(\log_s X/(512s))^{1/3}-9$. All powers and counts in the Lean statement are over the natural numbers. The upper and lower assertions use separate choices of $k$.

[The exact checker](scripts/check_tree.py) compares the detector with every word in the tested finite ranges, checks whole grids at small parameters, tests perturbed lifts with both signs and examines all actual moduli in four stages at seven bases. See [its output](checks/tree.txt). Numerical checks alone do not establish the infinite assertion.
