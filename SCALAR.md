# The price of choosing correction positions in advance

[The correction problem](COMPLETION.md) · [Several circles](FACTORS.md) · [Lean theorem](TwoPrimeWindows/FactorCost.lean) · [Constructor](scripts/scalar.py) · [Checks](checks/scalar.txt)

**How much does it cost to use one set of positions at every length?** On one circle with the final list of points known, the worst cost is [exactly the same](COMPLETION.md#8-the-exact-prefix-law-on-one-circle) for one length and for all prefixes. Allow a choice between the two endpoints of each step *after* the positions are fixed. The worst costs for steps between $2$ and $b$ now satisfy
$$
      F=\frac{2}{3}b^2+O(b),\qquad
      H=\frac{35}{48}b^2+O(b),\qquad
      H-F=\frac{b^2}{16}+O(b).
$$
Thus $H/F\to35/32$. Even restricting the choices to endpoints in the harder problem and allowing all modular factorizations in the easier one gives a strict gap for $b\ge82$. This is a sufficient cutoff. The first $b$ with a gap is open here.

## 1. The order of choices

Fix a finite nonempty set $\mathcal A$ of allowed integer multipliers with minimum $l\ge2$ and maximum $b$. Take any $x_0\in\mathbb R/\mathbb Z$ and sequence
$$
                    x_{j+1}=a_j x_j,\qquad a_j\in\mathcal A.
$$
Write $V_n=\{0,\ldots,n-1\}$, $S_y(B)=\sum_{j\in B}y_j$, and $\|t\|$ for distance to the nearest integer.

1. Given the orbit, retain a finite set $P$ of positions. The length $n$ is known for $F$. For $H$ one set must serve **all** lengths, however large.
2. At each position independently choose $y_j$ according to a fixed rule below.
3. Given any target word $C\subseteq V_n$ and any exterior word $A\subseteq V_n\setminus P$, there must be a correction $B\subseteq P\cap V_n$ with
$$
                   \|S_y(A)+S_y(B)-S_y(C)\|<1/3.
$$

The budget is the least integer bounding $|P|$ for every orbit under these quantifiers. Positions are labelled. The answer $B$ can change with the inputs. The strict radius matters, and the target must be an attainable sum on the same chosen list.

| Rule | Choices for the intermediate point |
|---|---|
| Endpoints | $x_j$ or $x_{j+1}$ |
| Divisors | $u x_j$ for a positive $u\mid a_j$ |
| Modular | $y_j=f x_j,\ x_{j+1}=g y_j$ on the circle for signed integers $f,g$ of absolute value at most $b$ |

## 2. Uniform estimates for any multiplier set

Put
$$
       \rho=\frac{l}{l-1},\qquad
       c(l,h)=2+\frac{\rho(h-2)}{h^2+h+\rho},\qquad
       c_*=\max_{h\in\mathcal A}c(l,h).
$$

**Theorem.** For $b\ge5$, under each of the three rules,
$$
\begin{aligned}
 \frac{2b^2-11b}{3}&\le F\le\frac{2b(b+1)}3+29,\\
 c_*\frac{b^2}{3}-4b-8&\le H\le c_*\frac{b(b+1)}3+b+29.
\end{aligned}
$$
The same errors work when the set of multipliers varies with $b$. The upper bounds use the modular rule. The lower bounds use only endpoints.

For the full set $\{2,\ldots,b\}$, the maximum occurs at $h=5$. Indeed $\rho=2$, and $c(2,h)\le35/16$ reduces to
$$
                         (h-5)(3h-14)\ge0.
$$
The two roots enclose no integer. Taking the difference in the finite bounds gives
$$
  \frac{b^2}{16}-\frac{14b}{3}-37
    \le H-F \le
  \frac{b^2}{16}+\frac{259b}{48}+29.
$$
The lower expression is positive from $82$ on.

The smaller multipliers make a measurable difference. The examples below are for $b\ge5$, with repeated entries ignored.

| Allowed multipliers | $H/b^2$ as $b\to\infty$ |
|---|---:|
| $\{b\}$ or $\{2,b\}$ | $2/3$ |
| $\{3,5,b\}$ | $5/7$ |
| $\{2,5,b\}$ or $\{2,\ldots,b\}$ | $35/48$ |

In particular just three multipliers recover the worst leading cost.

## 3. From characters to modular factors

The [higher-dimensional theorem](FACTORS.md) allows intermediate points described by inequalities on **all** integer frequencies. The two descriptions agree by the following elementary fact, proved here in any dimension. If $x,y\in\mathbb T^d$, then
$$
  \forall k\in\mathbb Z^d,\quad \|k\cdot y\|\le b\|k\cdot x\|
  \quad\Longleftrightarrow\quad
  y=f x\quad\text{for some integer }|f|\le b .
$$
One multiplier serves all coordinates. This is a special case of the familiar character argument on closed subgroups of the circle. The direct proof also gives the bound on the multiplier.

Call $(s,t)$ a pair if $s=k\cdot x-m,\ t=k\cdot y-n$ for integers $m,n$ and a common $k$. Pairs form an additive group and include $(1,0)$. For every $\delta>0$ take a pair with $s>0$ for which the positive integer $N$ satisfying $s<N\delta$ is as small as possible. If a smaller first coordinate were at least $\delta$, subtracting that pair would contradict minimality. Center $t$ by an integer, so $|t|\le bs$.

Divide any first coordinate $u\in[0,1]$ by $s$ with quotient $m=\lfloor u/s\rfloor$ and remainder $r$. For a pair $(u,v)$, we have $0\le r<\delta$ and $\|v-mt\|\le br$. Using $(1,0)$ first gives an integer $f$ with $|mt-f|\le br$. Thus $|f|\le b(ms+r)=b$ and
$$
                    |t-fs|\le |t|r+s|mt-f|\le2bs\delta.
$$
For every other pair with $u\in[0,1]$ this gives $\|v-fu\|\le4b\delta$. Apply this to the individual coordinates, reducing them modulo one. There are only finitely many candidate integers $f$, so one works exactly as $\delta$ tends to zero. The reverse direction follows from the triangle inequality.

Apply the fact twice at each position. Then $(a_j-gf)x_j=0$, with $|a_j-gf|\le b(b+1)$. Unless the point has order at most $b(b+1)$, this is an ordinary integer equality $gf=a_j$. Small torsion genuinely adds choices. For instance take $b=3,\ a_j=2,\ x_j=1/7$. The choice $y_j=3/7$ works with $f=g=3$, since $9\equiv2\bmod 7$.

## 4. An envelope independent of the choices

Use $L_0=b(b+1)$, $T=L_0/3$, $t_j=\|x_j\|$, and
$$
 w_j=\begin{cases}
 L_0t_j & (b+1)t_j<1,\\
 (b+1)t_{j+1} & \text{otherwise}.
 \end{cases}
$$
For every permitted choice,
$$
                 (b+1)t_{j+1}\le w_j\le L_0\|y_j\|.
$$
For the upper inequality in the second case use $t_{j+1}\le b\|y_j\|$. In the first case, if $t_j>0$ then $a_jx_j\ne0$, so $f\ne0$. Since $t_j\le |f|t_j<1-t_j$, we have $\|f x_j\|\ge t_j$. The zero case is immediate.

Call $j$ clean when $j>0$ and $w_{j-1},w_j<1$. Then $(b+1)t_j<1$ and $L_0t_j<1$. For nonzero $x_j$, this excludes torsion of order at most $L_0$, so $|f|\le a_j$. The step does not wrap. Consequently, including when $x_j=0$,
$$
                   L_0\|y_j\|\le w_{j+1}=a_j w_j.
$$

By the [two circle lemmas](COMPLETION.md), either of the following suffices at length $v$.

* The retained weight $\sum_{j\in V_v\cap P}w_j$ is strictly greater than $T$. The chosen positions can cover the whole circle within the required radius.
* Every omitted position is clean and $\sum_{j\in V_v\setminus P}w_{j+1}<T$. Copy the target on the chosen positions.

### A common estimate on runs

For a terminal position $m$, mark $E=\{i<m:w_i\ge1\}$. Keep the marks, their immediate successors, $0$ and $m$. The remaining positions are exactly the clean $j<m$. Each maximal consecutive run ends at the predecessor of a mark, or just before $m$. Denote these two sets of ends by $W$ and $R$, so $|R|\le1$. Also keep $R$ and any $D\subseteq W$. The cost is at most $2|E|+3+|D|$.

On a run ending in $j$, the sum of the following weights is at most $w_{j+1}+\rho w_j$, by geometric growth. Retaining the end removes $w_{j+1}$. The remaining sum through $m$ is therefore bounded by
$$
         \sum_{j\in W} w_{j+1}+\rho\sum_{j\in W}w_j
                  -\sum_{j\in D}w_{j+1}+2.                 \tag{1}
$$
We have $\sum_W w_{j+1}\le\sum_E w_i$.

If the remaining sum is at most $T+2$ and the set kept so far has size at most $4T$, at most 25 extra positions make the sum **strictly** less than $T$. Indeed there are at most $1+4T\le6T$ remaining runs. The sum of the following weights on each is at most twice the last following weight. While the total is at least $T$, one last following weight is at least $1/12$. Removing that end creates no new run. Since $25/12>2$, this suffices.

## 5. Constructing the sets

### A specified length

For a nonempty word use $m=n-1$. Write $S=\sum_{i\in E} w_i$ and $U=\sum_{j\in W} w_j$.

* If $|E|>T$, take $\lfloor T\rfloor+1$ marks. Their weight exceeds $T$.
* If $|E|\le T$ but $S+U>T$, take $E\cup W$. This costs at most $2T$.
* Otherwise use the common construction with $\lceil U\rceil$ ends from $W$. Each following weight at these ends is at least one, and $U\le|W|$. Since $\rho\le2$, (1) is at most $S+U+2\le T+2$. The cost before the last adjustment is at most $2|E|+U+4\le2T+4$.

This gives $F\le2T+29$. The empty word needs no positions.

### Every prefix

Use the fraction $\theta_j=\rho/(a_j+1)$ of a predecessor at a mark. Define a potential using the sets for terminal index $m$,
$$
 G(m)=\sum_{i\in E}w_i+\sum_{j\in W}\theta_j w_j .
$$
Within each group with multiplier $h$, take the $\lceil\rho |W_h|/(h+1)\rceil$ heaviest predecessors. Let $D$ be their union. It captures at least the fractional totals of both $w_j$ and $w_{j+1}$, since $w_{j+1}=h w_j$ in a group. Using
$$
                   \rho w_j=\theta_j(w_j+w_{j+1}),
$$
we see that (1) is at most $G(m)+2$.

The rounded cost is at most $2|E|+\sum_W\theta_j+b+4$. The coefficient in the theorem comes from paying for the mark, successor and fractional predecessor together. For a multiplier $h$ and $\theta=\rho/(h+1)$,
$$
                 \frac{2+\theta}{1+\theta/h}=c(l,h).
$$
A mark with predecessor $j\in W$ has $w_{j+1}\ge1$, so its cost $2+\theta_j$ is at most $c_*(w_{j+1}+\theta_j w_j)$. A mark without such a predecessor has cost at most twice its weight. Hence the total cost before adjustment is at most $c_*G(m)+b+4$.

On a finite horizon $N>0$, stop at the first $m<N$ with $G(m+1)>T$, or at $N-1$ if there is no crossing. We have $G(m)\le T$, so the adjustment gives the small exterior condition for all $v\le m+1$. Its size hypothesis follows from $c_*\le35/16,\ b\le T,\ T\ge10$. When there is a crossing, the retained weight through $m$ is at least
$$
                    G(m)+w_m+\sum_{j\in R}w_j\ \ge\ G(m+1).
$$
Indeed the only possible new mark is $m$, and the only new predecessor is in $R$. This gives the large retained weight condition for all later prefixes. Both estimates use the same set.

Finally [take a cluster point](TwoPrimeWindows/ReturnPrefixes.lean) of the sets as $N\to\infty$. Agreement on each finite interval preserves the choices, and the uniform size bound makes the limit finite.

## 6. Matching lower bounds using only endpoints

Choose $h\in\mathcal A$ maximizing $c(l,h)$. Use $L$ copies of $l$ followed by $h,b,b$ and repeat. Here $L$ is a separate parameter from $L_0$. Take
$$
   x_0=\frac1{h l^L b^2-1},\qquad
   \eta=\frac1{h l^L},\qquad
   z=\frac1{b^2-\eta},\qquad K=\frac1{3z}.
$$
The orbit returns modulo one after $L+3$ steps, since $b^2 z=1+\eta z$. Given $P$, at selected positions use the smaller of the two endpoint representatives. At omitted positions use the larger. In units of $z$, one period is as follows.

| Position in the period | Selected | Omitted |
|---|---:|---:|
| $0\le i<L$ | $l^i\eta$ | $l^{i+1}\eta$ |
| $L$ | $1/h$ | $1$ |
| $L+1$ | $1$ | $b$ |
| $L+2$ | $\eta$ | $b$ |

Write $G_j$ for the selected total in these units in the first $j$ full periods. If $G_j\le K-b$, the omitted total must be less than $K$. Otherwise take omitted positions until their total first reaches $K$. It is at most $K+b$. Let the target use these positions and **all** retained positions of the prefix. Prescribe an empty exterior. For any correction the target minus the answer lies in $[K,2K]$ in units of $z$, giving an error in the closed middle third.

Let $p$ count all positions in $P$ of types $L+1,L+2$, and $q$ the others. Thus $p+q=|P|$. If $G_j\le K-b$ then
$$
           p\ge2j-b/3,\qquad
           q\ge jD-K,\qquad
           D=1+\rho(1/h-\eta).                              \tag{2}
$$
Indeed each omitted position of the last two types contributes $b$. The total outside the last two types, with none selected, is $D$ per period. Each selection there removes at most one unit. Independently,
$$
                    G_j\le j(1+\eta)+q/h .                  \tag{3}
$$

### Lower bound at a specified length

Take $L=0,\ h=b$, so that all multipliers are $b$. Use $j=\lceil(b^2-5b)/3\rceil$ periods. Even if every position is selected,
$$
                  G_j\le j(1+2/b)\le K-b.
$$
By (2), $|P|\ge2j-b/3\ge(2b^2-11b)/3$.

### Lower bound when every prefix must work

Choose $L=\lceil\log_l b\rceil\cdot2$, so $b^2\eta\le1/2$. We use only the prefixes ending at the first $b^2$ period boundaries. If $G_{b^2}\le K-b$, (2) already gives more than the required lower bound. Otherwise take $j<b^2$ with $G_j\le K-b<G_{j+1}$. Write
$$
                  Y=b^2/3-b-2,\qquad M=|P|+4b/3+3.
$$
Adding the two bounds in (2) gives $M\ge(3+\rho/h)j-Y$, using $j\rho\eta\le1$. Applying (3) at $j+1$ gives $q\ge h(Y-j)$. Combining it with the first inequality in (2) yields $M\ge hY-(h-2)j$. Multiply the first bound on $M$ by $h-2$ and the second by $3+\rho/h$. The $j$-terms cancel, leaving
$$
                      M\ge c(l,h)Y .
$$
As $c(l,h)\le35/16$, we get the stated lower bound. No choice of a nontrivial proper divisor has been used.

## 7. Reproduce the results

The constructor accepts a numerator, a positive denominator and the multiplier list, including the last step. Its optional `--fixed` flag serves just the final length. The output uses zero-based indices. No divisor choices are supplied.

```sh
python3 -B scripts/scalar.py 1 99999 2 2 2 2 2 5 7 7 3 2 5 5 3
python3 -B scripts/check_scalar.py
```

The example returns $\{0,7,8,9,10,11,12\}$. The [checker](scripts/check_scalar.py) compares every character with bounded multiples on small two-dimensional tori, independently tests the worst signed modular choices for the constructed sets, and checks actual adverse words against every possible correction on small periodic instances. The larger examples report sizes of valid sets, with no assertion of exact finite optimality. See the [full output](checks/scalar.txt).

| Claim | Lean source |
|---|---|
| Character comparison and torsion | [FactorDual](TwoPrimeWindows/FactorDual.lean) |
| The envelope for all intermediate points | [FactorCircle](TwoPrimeWindows/FactorCircle.lean) |
| Runs, rounding and strict inequalities | [FactorWeights](TwoPrimeWindows/FactorWeights.lean), [FactorRounding](TwoPrimeWindows/FactorRounding.lean), [FactorMasks](TwoPrimeWindows/FactorMasks.lean) |
| Upper bounds, including one set on the infinite orbit | [FactorUpper](TwoPrimeWindows/FactorUpper.lean), [FactorRates](TwoPrimeWindows/FactorRates.lean) |
| Adverse words and periodic examples | [FactorObstruction](TwoPrimeWindows/FactorObstruction.lean), [FactorCycle](TwoPrimeWindows/FactorCycle.lean), [FactorPeriod](TwoPrimeWindows/FactorPeriod.lean) |
| Matching lower bounds | [FactorLower](TwoPrimeWindows/FactorLower.lean) |
| The two costs, finite errors and strict separation | [FactorCost](TwoPrimeWindows/FactorCost.lean) |

The finite inequalities, including their constants, are Lean theorems. The limit and the asymptotic table are direct consequences. This addresses the correction problem defined above. Sharp lower-order terms and finite optima remain open here.
