# Recognizing integers with log-log overhead

[Combined theorem in Lean](TwoPrimeWindows/PairedSchedule.lean) · [Exact counter](scripts/paired.py) · [Checks](checks/paired.txt) · [General lower bound](SECOND_ORDER.md)

## 1. The result

Fix an integer $s\ge3$. A profile assigns a residue to every positive modulus and respects reduction to each divisor. At modulus $q$, divide the least nonnegative residue by $q$ and write $t_q$ for this point of the circle. A hit means
$$
                         1/s<t_q<1-1/s .
$$
A set of moduli recognizes the integers if the profiles with only finitely many hits are exactly those of the signed integers.

**Theorem.** There is an explicit recognizing set $\mathcal Q$ such that every fixed positive integer divides every sufficiently late test. Its count of distinct moduli satisfies
$$
 \boxed{\displaystyle
       N(X)=\#(\mathcal Q\cap[1,X])=\log_s X+\Theta_s(\log\log X).}
$$
The set is independent of both the input and the cutoff. The estimates hold throughout the gaps between successive moduli.

**Optimality within a class.** This schedule has a tested multiple of all earlier tests in every sufficiently large interval $(X,X^2]$. The [power interval theorem](POWER_GAPS.md) proves that every recognizing set with this property needs at least order $\log\log X$ surplus. See the [combined upper bound and cut property in Lean](TwoPrimeWindows/PairedSharp.lean).

The [earlier construction](TREE.md) gives a cube-root error. In that construction one chain of powers is prescribed and the task is to add a few multipliers to it. Here we use **two long chains of comparable length**. The residual fractions from the chains must satisfy one integral equation. After excluding a carry, the two surviving words would differ by multiplication by a number with units digit two. This is impossible for nonzero words made of zeros and ones.

For instance, at $s=3$, put $D=3^d$, $W=D+2$ and $u=(D+3)/2$. On a grid of order $Du$, roughly $3^{2d}/2$, two chains
$$
                  1,3,\ldots,3^d,\qquad W,3W,\ldots,3^{d-1}W
$$
and the four extra multipliers $2,4,(D+1)/2,2W$ detect every nonzero point at closed distance at least $1/3$. The theorem needs the stronger version below with an error of either sign, actual integer moduli, and an argument that removes the endpoints in the infinite problem.

## 2. The finite detector

Let
$$
\begin{aligned}
 m&=2+s(2s-6),& c&=\lceil\log_2(2m)\rceil,& H&=2^c,\\
 D&=s^d,& S&=(D-1)/(s-1),& V&=S+1,\\
 W&=D+m,& u&=S+2(s-2). &&
\end{aligned}
$$
Take $d\ge c$. The proof only needs $d\ge2$ and $D\ge H$. We use
$$
     m\equiv2\pmod s,\qquad W+1=(s-1)u,\qquad
     2m\le H\le D,\qquad s\le u\le D .
$$
Define lists of multipliers, discarding duplicates,
$$
\begin{aligned}
 L_d &= \{s^i:0\le i<d\},\\
 M_d &= L_d\cup\{D,V\}\cup\{2^i:0\le i\le c\},\\
 R_d &= M_d\cup W(L_d\cup\{2\}).
\end{aligned}
$$
A strict miss at $v$ means $\|vt\|<1/s$, with the norm denoting distance to the nearest integer. For a ratio $N$ let $\epsilon$ be a signed error with $Nt\equiv\epsilon\bmod1$.

**Finite lifting theorem.** In each row, if every listed test is a strict miss and the indicated error bound holds, then $t\equiv\epsilon/N\bmod1$.

| Ratio $N$ | Multipliers | Error bound |
|---:|---|---|
| $V$ | $L_d$ | $\lvert\epsilon\rvert<1/D$ |
| $W$ | $M_d$ | $\lvert\epsilon\rvert<1/(W+1)$ |
| $Du$ | $R_d$ | $\lvert\epsilon\rvert<1/(W+1)$ |

All applications are rational. In fact the first row permits weak misses. It is the [ordinary block lemma](OPTIMAL_SAMPLING.md#the-block-lemma).

### Extracting a word

For $0\le t<1$, misses on $L_d$ give
$$
                 Dt=(s-1)a+z,\qquad 0\le z\le1,                  \tag{1}
$$
where the base-$s$ digits of $a$ are all zero or one. Indeed, the next digit of $t$ is zero or $s-1$ at each step. A remainder equal to one is allowed when a weak miss lands on an endpoint.

For the first row of the table this gives
$$
                   Vt=a+\frac{(s-2)a+Vz}{D}.
$$
The numerator in the fraction is in $[0,D]$, with complementary numerator $(s-2)(S-a)+V(1-z)$. One of these two numerators must be strictly below one. In the first case $a=0$ and $Vt=\epsilon$. In the second $a=S$ and $Vt=V+\epsilon$. This proves that row.

### The extra test at V

In the last two rows, use the representative of $t$ nearest zero and negate $t,\epsilon$ together if necessary. This gives $0\le t<1/s$. Each consecutive doubling keeps the doubled number below $1/s$, since twice a number below $1/s$ is below $1-1/s$. Thus
$$
                              0\le t<1/(sH).
$$
From (1),
$$
                Vt=a+\frac{(s-2)t+z}{s-1}.
$$
The fraction is nonnegative and strictly below $2/s\le1-1/s$. The miss at $V$ forces the fraction below $1/s$. Consequently
$$
      z<1-1/s,\qquad
      Wt=(s-1)a+y,\qquad
      0\le y=mt+z<1-\frac1{2s}.                                   \tag{2}
$$
This proves the second row as follows. The number $y$ is congruent to $\epsilon$, whose magnitude is below $1/(2s)$. Thus $y=\epsilon$ and $mt\le\epsilon<1/W$. Now $Wt$ and $\epsilon$ are congruent and both in $[0,1)$, so they are equal.

### Why the two words must vanish

In the last row, misses at $W,2W$ give $\|y\|<1/(2s)$. By (2) this means $0\le y<1/(2s)$. The second chain gives a second word,
$$
                   Dy=(s-1)b+w,\qquad 0\le w\le1,
$$
where $b$ also uses only zero and one. By the congruence at $Du$, write $uz=r+\epsilon$ with $r$ integral. Substituting $y=mt+z$ and $D+m+1=(s-1)u$ gives the key equality
$$
             \boxed{z+w=(s-1)(ma+r-b)+(s-1)\epsilon.}              \tag{3}
$$
The left side belongs to $[0,2-1/s)$. The last term on the right has magnitude less than $1/u\le1/s$. No nonzero multiple of $s-1$ fits, including at $s=3$. Therefore
$$
                b=ma+r,\qquad z+w=(s-1)\epsilon .
$$
In particular $\epsilon\ge0$ and $0\le uz\le u(s-1)\epsilon<1$, so $r=0$. If $a\ne0$, remove the maximal power of $s$ dividing it. The quotient has units digit one, while multiplying by $m$ produces units digit two. Thus $ma$ cannot be $b$. We get $a=b=0$, $Du\,t=uz=\epsilon$, as required. This argument uses no primality assumption.

**A failure without the test at $V$.** For $s=3$ and $d\ge3$, put $t=V/(Du)$. We have $V=u-1$, $WV=Du+1$. Every $3^i t$, $i<d$, is below $1/3$, and $Dt=1-1/u$. Both $2t$ and $4t$ are below $1/3$. The second chain and $2W$ miss since $Wt\equiv1/(Du)$. But $Vt=(D+1)^2/(2D(D+3))$ lies strictly between $1/3$ and $2/3$. The guard removes a genuine family of counterexamples to the shortened list.

## 3. The four lists of actual moduli

At an end $J$, using a multiplier $v$ means testing $J/v$. This requires $v\mid J$, in which case $t_{J/v}=v t_J\bmod1$. If the previous end is $E\mid J$ and $a_0$ represents the profile at $E$, the finite theorem applies to $N=J/E$ with $\epsilon=a_0/E$. Its conclusion says that **the same integer** represents the profile at $J$.

Enter a block at $A$ with $DHG\mid A$. Here $G$ is a common divisor we want to preserve in every test. Define
$$
            B=VA,\qquad P=WB,\qquad Y=DuB,\qquad T=WY=DuP .
$$
Take the following lists in order, with terms in each list sorted and repetitions removed.

| Range | Moduli |
|---|---|
| $(A,B]$ | $B/v$ for $v\in L_d$ |
| $(B,P]$ | $P/v$ for $v\in M_d$ |
| $(P,Y]$ | $Y/v$ for $v\in L_d\cup\{2\}$ |
| $(Y,T]$ | $T/v$ for $v\in M_d$ |

In the first list $s^{d-1}<V\le D$, and the divisors are present in $A$. The second and fourth lists use only divisors of $VDH$, each at most $D<W$. The third list fits because $s^{d-1}W<Du$ and $2\le s^{d-1}$. Every test is a multiple of $G$ and divides $T$. The last two lists together implement $R_d$ at $T$. The proof only needs $P\mid T$ and $Y\mid T$. Indeed $P$ does not divide $Y$, since $W>D$ and $\gcd(W,u)=1$.

Suppose $\lvert a_0\rvert<A/D$ at entry and all four lists miss strictly. Apply the three rows of the finite theorem in order. For the last two, use $W+1\le2D$ and $V\ge2$, which give $(W+1)\lvert a_0\rvert<B<P$. This carries $a_0$ to $T$.

**The doubling step.** The end $T$ is a multiple of $D^2HG$, and $T\ge DA$ implies $\lvert a_0\rvert<T/D^2$. The next block may therefore use length $2d$. The same proof works however many times the length is doubled.

## 4. The schedule and its restart

Let $\ell=\lceil\log_2 s\rceil$. Start with the single test $s^c$. At cycle $i=0,1,\ldots$, let $P_0$ denote the previous end. It is divisible by $s^c i!$. Put
$$
       F=2(i+1),\qquad 2^t<F\le2^{t+1},\qquad h=\ell c+i.
$$
Start this cycle with
$$
         2P_0,\ldots,2^t P_0,\qquad
         FP_0,2FP_0,\ldots,2^hFP_0=A .
$$
The first part is empty when $t=0$. We have $t\le i\le h$. Every term divides $A$, and $s^c H(i+1)!\mid A$.

Next run $2^i$ blocks from Section 3 with $G=(i+1)!$, starting with length $d=c$ and doubling at each block. The end is the new $P_0$. Every term in cycle $i$ is a multiple of $i!$. This proves eventual divisibility by every fixed integer.

If there are finitely many hits, eventually all misses are strict. Indeed an endpoint at $q$ and another at a multiple of $sq$ cannot coexist, since the latter reduces to zero modulo $q$.

Enter any cycle after this point. On the second part of the opening list all the small representatives are equal. At consecutive doubles $q,2q$ the two representatives differ by a multiple of $q$ of magnitude less than $3q/s\le q$. Thus a single $a_0$ represents the profile at $A$ with
$$
              \lvert a_0\rvert<FP_0/s=A/(s2^h)\le A/s^c.
$$
This starts the whole run of blocks. At the start of the next cycle, the preceding representative at $P_0$ propagates to $2^tP_0$ by doubling. The new one at $A$ agrees with it modulo $2^tP_0$, since $t\le h$. Their sizes add to strictly less than
$$
               (1+2)2^tP_0/s\le2^tP_0 .
$$
So they coincide. This repeats indefinitely, and the ends contain every fixed divisor eventually. The profile is the integer $a_0$. Conversely an integer $a_0$ cannot hit at any $q>s\lvert a_0\rvert$.

## 5. Cost inside and between cycles

Each list in Section 3 consists of one progression of ratio $s$ and at most $c+2$ other terms. In a range from $p$ to $q$ the progression costs at most $1+\log_s(\min(X,q)/p)$ tests through any $X\ge p$. Adding over the four lists gives at most $2c+9$ surplus per block. The opening list has at most $2h+2$ terms. Thus a cycle incurs at most $K2^i$ surplus for
$$
                              K=2\ell c+4c+11.
$$
Geometric summation gives a total of at most $1+K2^{i+1}$ through any part of cycle $i$. The preceding cycle, when $i\ge1$, already ends at a multiple of $s^{c2^{2^{i-1}}}$. This gives the asserted upper bound.

For the matching lower bound on this set, follow just the opening lists and the four main progressions. All jumps have ratio at most $s$. Each of the four first jumps in a block has ratio at most $s-1$. These are $V/s^{d-1}$, $W/D$, $su/W$ and $W/D$, in order. The first uses $V\le(s-1)s^{d-1}$. The third uses $su=W+1+u\le2W$. Each completed block therefore earns four factors of $s/(s-1)$ in the comparison between $s^{N(X)}$ and $X$.

There are $4d+2$ steps along the four progressions. The lengths double within a cycle. Consequently the cycle has at most $K2^{2^i}$ selected steps, and its end has logarithm to base $s$ at most $K2^{2^{i+1}}$, by induction. At any point in cycle $i$ there are already $\gg 2^i$ earlier small jumps, with one incomplete jump costing at most a factor of $s$. This proves the lower bound.

**Exact integer form.** The [combined theorem](TwoPrimeWindows/PairedSchedule.lean) gives both estimates below for the same schedule.
$$
\begin{aligned}
 &X\ge1,\quad k\ge1,\quad X<s^{2^k}
          &&\Longrightarrow\quad s^{N(X)}\le Xs^{(4K+1)k},\\
 &X\ge s^c
          &&\Longrightarrow\quad \exists k\ge0,\quad
              X<s^{K2^{2k}},\quad s^k X\le(s-1)^k s^{N(X)+c+1}.
\end{aligned}
$$
The two choices of $k$ are independent. The constants are convenient upper estimates.

## 6. Verification

The formal statements use the namespace `LocalTransfer.Dyadic.Profile.Paired`. The selected declarations and their checked axioms are in the [root audit](TwoPrimeWindows.lean) and [report](checks/lean.txt). The Lean proof scales phases by the modulus and uses integer arithmetic. The example omitting $V$ above is a written calculation.

| Result | Lean source |
|---|---|
| The two digit words and the obstruction at the units digit | [PairedWords](TwoPrimeWindows/PairedWords.lean) |
| Existence of all parameters and the exact congruences | [PairedSetup](TwoPrimeWindows/PairedSetup.lean) |
| Doubling and the margin supplied by $V$ | [PairedArcs](TwoPrimeWindows/PairedArcs.lean) |
| Excluding a carry in (3), including a signed error | [PairedCarry](TwoPrimeWindows/PairedCarry.lean) |
| The detector and the preliminary step supplying $W$ | [PairedDetector](TwoPrimeWindows/PairedDetector.lean) |
| Actual readings, sign choice and propagation | [PairedReadings](TwoPrimeWindows/PairedReadings.lean) and [PairedLift](TwoPrimeWindows/PairedLift.lean) |
| Counting inside both chains, with all required divisors | [PairedBudget](TwoPrimeWindows/PairedBudget.lean) and [PairedStock](TwoPrimeWindows/PairedStock.lean) |
| Doubling the available length at constant surplus | [PairedBlock](TwoPrimeWindows/PairedBlock.lean) |
| Iteration and restarting | [PairedRun](TwoPrimeWindows/PairedRun.lean) and [PairedCycle](TwoPrimeWindows/PairedCycle.lean) |
| Recognition and the two bounds at every cutoff | [PairedSchedule](TwoPrimeWindows/PairedSchedule.lean), `log_log_schedule` |
| Common lemmas on infinite lists, also used for the cube-root schedule | [TreeSchedule](TwoPrimeWindows/TreeSchedule.lean) and [SeriesCost](TwoPrimeWindows/SeriesCost.lean) |

Run the [exact counter](scripts/paired.py) from the repository root. The second argument is the exponent in the cutoff $s^k$.

```sh
python3 -B scripts/paired.py 3 10 --list
python3 -B scripts/paired.py 3 1000000
python3 -B scripts/check_paired.py
```

| Base | Exponent | Number of tests | Surplus |
|---:|---:|---:|---:|
| 3 | 1,000 | 1,147 | 147 |
| 3 | 10,000 | 10,267 | 267 |
| 3 | 100,000 | 100,302 | 302 |
| 3 | 1,000,000 | 1,000,497 | 497 |
| 4 | 10,000 | 10,319 | 319 |
| 5 | 10,000 | 10,472 | 472 |

The functions `count(s, x)` and `moduli(s, x)` take an arbitrary integer cutoff $x$. The counter skips whole geometric progressions. The [independent checker](scripts/check_paired.py) builds the tests directly from the division lists. It checks 4,262,562 grid positions with zero and signed errors, 98 failures when $V$ is omitted, 141 ends and 9,612 cutoff comparisons. See the [recorded output](checks/paired.txt). These checks are finite, and the counts refer to this specific schedule.
