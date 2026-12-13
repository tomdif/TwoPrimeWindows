# The price of choosing correction positions in advance

[The correction problem](COMPLETION.md) · [Several circles](FACTORS.md) · [Lean theorem](TwoPrimeWindows/FactorAccuracy.lean) · [Constructor](scripts/scalar.py) · [Checks](checks/scalar.txt)

**How much does it cost to use one set of positions at every length?** On one circle with the final list of points known, the worst cost is [exactly the same](COMPLETION.md#8-the-exact-prefix-law-on-one-circle) for one length and for all prefixes. Allow a choice between the two endpoints of each step *after* the positions are fixed. The worst costs for steps between $2$ and $b$ now satisfy
$$
      F=\frac{2}{3}b^2+O(b),\qquad
      H=\frac{35}{48}b^2+O(1),\qquad
      H-F=\frac{b^2}{16}+O(b).
$$
Thus $H/F\to35/32$. Even restricting the choices to endpoints in the harder problem and allowing all modular factorizations in the easier one gives a strict gap for $b\ge34$. This is a sufficient cutoff. The first $b$ with a gap is open here.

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
 \frac{2b^2-11b}{3}&\le F\le\frac{2b(b+1)}3+9,\\
 c_*\frac{b^2}{3}-39&\le H\le c_*\frac{b^2}3+11.
\end{aligned}
$$
The same errors work when the set of multipliers varies with $b$. The upper bounds use the modular rule. The lower bounds use only endpoints.

For the full set $\{2,\ldots,b\}$, the maximum occurs at $h=5$. Indeed $\rho=2$, and $c(2,h)\le35/16$ reduces to
$$
                         (h-5)(3h-14)\ge0.
$$
The two roots enclose no integer. Taking the difference in the finite bounds gives
$$
  \frac{b^2}{16}-\frac{2b}{3}-48
    \le H-F \le
  \frac{b^2}{16}+\frac{11b}{3}+11.
$$
The lower expression is positive from $34$ on.

The smaller multipliers make a measurable difference. The examples below are for $b\ge5$, with repeated entries ignored.

| Allowed multipliers | $H/b^2$ as $b\to\infty$ |
|---|---:|
| $\{b\}$ or $\{2,b\}$ | $2/3$ |
| $\{3,5,b\}$ | $5/7$ |
| $\{2,5,b\}$ or $\{2,\ldots,b\}$ | $35/48$ |

In particular just three multipliers recover the worst leading cost. Much more is true. Keeping only $l,h,b$ for a maximizer $h$, and at the same time reducing the modular rule to endpoints, lowers $H$ by **at most 50** for every $b\ge5$. Compare the two ends of the same interval in the theorem.

The first row of the table conceals a linear difference. The two centers are
$$
 \begin{aligned}
  c(b,b)b^2/3&=(2b^2+b-2)/3,\\
  c(2,b)b^2/3&=2b(b+1)/3-\frac{2b(3b+2)}{3(b^2+b+2)} .
 \end{aligned}
$$
The last fraction is between zero and two. Hence adding doubling to a single multiplier gives
$$
 \frac{b-154}{3}\le H(\{2,b\})-H(\{b\})\le\frac{b+152}{3}.
$$
In particular the increase is $b/3+O(1)$. The finite bounds hold even if the two budgets use different rules.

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
 w_j=\max\big((b+1)t_{j+1},\,L_0\min(t_j,1-bt_j)\big).
$$
For every permitted choice,
$$
                 (b+1)t_{j+1}\le w_j\le L_0\|y_j\|.
$$
For the first term of the maximum use $t_{j+1}\le b\|y_j\|$. For the second term we may assume $0<t_j<1/b$, since otherwise that term is nonpositive. Then $a_j x_j\ne0$, so $f\ne0$. Because $t_j\le |f|t_j\le bt_j<1$, we have $\|f x_j\|\ge\min(t_j,1-bt_j)$. Whenever $(b+1)t_j<1$, the weight is exactly $L_0 t_j$ by $t_{j+1}\le b t_j$.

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

If the remaining sum is at most $T+2$ and $|E|\le T$, at most **five** extra positions make the sum strictly less than $T$. Indeed there are at most $|E|+1\le T+1$ remaining runs, since deleting right endpoints creates no new run. The sum of the following weights on each is at most twice the last following weight. While the total is at least $T$, one last following weight is at least $T/(2(T+1))\ge5/12$ as $T\ge10$. Remove that end. Since $5\cdot5/12>2$, this suffices.

## 5. Constructing the sets

### A specified length

For a nonempty word use $m=n-1$. Write $S=\sum_{i\in E} w_i$ and $U=\sum_{j\in W} w_j$.

* If $|E|>T$, take $\lfloor T\rfloor+1$ marks. Their weight exceeds $T$.
* If $|E|\le T$ but $S+U>T$, take $E\cup W$. This costs at most $2T$.
* Otherwise use the common construction with $\lceil U\rceil$ ends from $W$. Each following weight at these ends is at least one, and $U\le|W|$. Since $\rho\le2$, (1) is at most $S+U+2\le T+2$. The cost before the last adjustment is at most $2|E|+U+4\le2T+4$.

This gives $F\le2T+9$. The empty word needs no positions.

### Every prefix

Use the fraction $\theta_j=\rho/(a_j+1)$ of a predecessor at a mark. Define a potential using the sets for terminal index $m$,
$$
 G(m)=\sum_{i\in E}w_i+\sum_{j\in W}\theta_j w_j .
$$
We can round these fractions to a set $D\subseteq W$ satisfying all three inequalities
$$
 \begin{aligned}
 |D|&\le\sum_{j\in W}\theta_j+2,\\
 \sum_{j\in D} w_j&\ge\sum_{j\in W}\theta_j w_j,\qquad
 \sum_{j\in D} w_{j+1}\ge\sum_{j\in W}\theta_j w_{j+1}.
 \end{aligned}
$$
As long as three fractional positions remain, there is a nonzero dependence between their columns $(w_j,w_{j+1})$ in the plane. Choose its sign so the sum of its coefficients is nonpositive. Move the three fractions along the dependence until the first hits zero or one. Both totals are preserved and the cost cannot increase. Keep integral positions fixed. Round up the last two fractions, or fewer if fewer remain. This is [proved directly in Lean](TwoPrimeWindows/FactorFractional.lean).

A simpler alternative within any one multiplier group takes the heaviest $\lceil\sum\theta_j\rceil$ positions in that group. Both gains are proportional within the group. The constructor can use this alternative when it gives a set no larger than the first procedure.

By $\rho w_j=\theta_j(w_j+w_{j+1})$, the sum in (1) is at most $G(m)+2$. We need an accurate count of the positions used.

### Counting consecutive marks

Set $\beta=(b^2+1)/L_0\in[2/3,1]$. A mark $i$ with $w_{i+1}<1$ must satisfy $\beta w_i\ge1$. To see this, the endpoint choice $y_i=x_{i+1}$ gives $L_0 t_{i+1}\ge w_i\ge1$. Thus the definition of $w_{i+1}$ forces $L_0(1-bt_{i+1})<1$. Using $(b+1)t_{i+1}\le w_i$ gives
$$
                  L_0-1<b^2w_i,\qquad L_0<(b^2+1)w_i.
$$

Charge two positions to a mark with $w_{i+1}<1$, and one to a mark followed by weight at least one. In the latter case the successor is another mark or is already covered by the terminal position. The positions $0,m$ and the possible last end in $R$ add at most three.

For a mark with predecessor $j\in W$ set $h=a_j$, $\theta=\rho/(h+1)$. The coefficient in the theorem comes from the exact ratio
$$
                 \frac{2+\theta}{1+\theta/h}=c(l,h).
$$
In the case charged two positions the fractional cost $2+\theta$ is at most $c_*\beta(w_{j+1}+\theta w_j)$, since $\beta w_{j+1}\ge1$. In the case charged one, use $1+\theta\le\beta(2+\theta)$ and $w_{j+1}\ge1$. The same bound holds. For a mark without a predecessor in $W$, use the same comparison with $\theta=0$ and $c_*\ge2$. Summing, the set before the final adjustment costs at most $c_*\beta G(m)+5$, including the rounding allowance.

On a finite horizon $N>0$, stop at the first $m<N$ with $G(m+1)>T$, or at $N-1$ if there is no crossing. We have $G(m)\le T$, so the adjustment gives the small exterior condition for all $v\le m+1$. The number of marks is at most $G(m)$. When there is a crossing, the retained weight through $m$ is at least
$$
                    G(m)+w_m+\sum_{j\in R}w_j\ \ge\ G(m+1).
$$
Indeed the only possible new mark is $m$, and the only new predecessor is in $R$. This gives the large retained weight condition for all later prefixes. Both estimates use the same set. The total cost is at most
$$
        c_*\beta T+10=c_*\frac{b^2+1}{3}+10\le c_*\frac{b^2}{3}+11.
$$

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

Put $Y=b^2/3$, so $Y-1/6\le K\le Y$. Take $L=2\lceil\log_l b\rceil$, so $b^2\eta\le1/2$. We use only the prefixes ending at the first $b^2$ period boundaries. In this proof $h\ge3$, since $c(l,b)>2=c(l,2)$. In particular $1\le D\le5/3$.

The largest possible selected total per period is $D+2\eta$, by summing the selected column. Thus $G_n\le nD+1$ for $n\le b^2$. For $a=1$ or $b$, take the last period before the first strict crossing of $K-a$, or the final period if there is no crossing. Its index $n$, the number of periods completed, satisfies
$$
                G_n\le K-a,\qquad nD\ge Y-a-3.
$$
In the crossing case use $K-a<G_{n+1}\le(n+1)D+1$.

Write $j$ for this index at $a=1$. Call the omitted weight at types $0,\ldots,L$ the small part. At this prefix at least one of the following holds.

* The total omitted weight is less than $K$.
* The small part is less than $b$.

Indeed, suppose both inequalities fail. If the large omitted positions alone have total at least $K$, take them until their sum first reaches $K-b$, with sum then at most $K$. Otherwise take all large omitted positions. Complete the sum to $[K,K+1]$ with the small part. This works since every small term is at most one. The same target as before, together with $G_j\le K-1$, rules out a correction.

**When the total is small**, put $d=\max(0,2j-p)$ and $M=p+q$. At least $d$ large positions have been omitted. Therefore
$$
        bd+jD-q<K,\qquad p\ge2j-d .
$$
Since $j\rho\eta\le1$, we get
$$
 M\ge (3+\rho/h)j-Y-1+(b-1)d.                              \tag{4}
$$
If $j=b^2$ then $p\ge2b^2-b/3$ already suffices. Otherwise $G_{j+1}>K-1$, so by (3) and $(j+1)\eta\le1/2$ we have $q\ge h(Y-3-j)$. Hence
$$
 M\ge h(Y-3)-(h-2)j-d.                                    \tag{5}
$$
Multiply (4) by $h(h-2)$ and (5) by $3h+\rho$. The $j$-terms cancel. The remaining coefficient of $d$ is nonnegative, since $h(h-2)(b-1)\ge3h+\rho$. The coefficient of $M$ is $h^2+h+\rho$, and the total constant lost is
$$
        h(h-2)+3h(3h+\rho)\le10(h^2+h+\rho).
$$
Consequently $M\ge c(l,h)Y-10$.

**When the small part is small**, there is at most one small term per period exceeding $1/3$, namely the type $L$ position. Selecting $q$ small positions can remove at most $(q+2j)/3$ of the original $jD$. Thus
$$
                     q\ge(3D-2)j-3b.
$$
Take the earlier index $k$ for $a=b$, so $p\ge2k-b/3$ by (2). Set $i=\min(j,k+b)$. Both $jD$ and $(k+b)D$ are at least $Y-4$. Add the last two count estimates, using $j\ge i$ and $k\ge i-b$, to get
$$
         M\ge 3Di-16b/3\ge 3Y-16b/3-12\ge c(l,h)Y-39 .
$$
The final step uses $c(l,h)\le35/16$ and $13b^2/48-16b/3+27\ge0$, by completing the square. This proves the lower bound with an error independent of the multipliers. Every adverse choice uses only endpoints.

## 7. Reproduce the results

The constructor accepts a numerator, a positive denominator and the multiplier list, including the last step. Its optional `--fixed` flag serves just the final length. The output uses zero-based indices. No divisor choices are supplied.

```sh
python3 -B scripts/scalar.py 1 99999 2 2 2 2 2 5 7 7 3 2 5 5 3
python3 -B scripts/check_scalar.py
```

The example returns $\{0,7,8,9,10,11,12\}$. The [checker](scripts/check_scalar.py) compares every character with bounded multiples on small two-dimensional tori, independently tests the worst signed modular choices for the constructed sets, checks 9,375 joint rounding instances and verifies actual adverse words against every possible correction on small periodic instances. The larger examples report sizes of valid sets, with no assertion of exact finite optimality. See the [full output](checks/scalar.txt).

| Claim | Lean source |
|---|---|
| Character comparison and torsion | [FactorDual](TwoPrimeWindows/FactorDual.lean) |
| The envelope for all intermediate points | [FactorCircle](TwoPrimeWindows/FactorCircle.lean) |
| Runs, rounding and strict inequalities | [FactorWeights](TwoPrimeWindows/FactorWeights.lean), [FactorRounding](TwoPrimeWindows/FactorRounding.lean), [FactorMasks](TwoPrimeWindows/FactorMasks.lean), [FactorFractional](TwoPrimeWindows/FactorFractional.lean) |
| Upper bounds, including one set on the infinite orbit | [FactorUpper](TwoPrimeWindows/FactorUpper.lean), [FactorRates](TwoPrimeWindows/FactorRates.lean), [FactorTight](TwoPrimeWindows/FactorTight.lean) |
| Adverse words and periodic examples | [FactorObstruction](TwoPrimeWindows/FactorObstruction.lean), [FactorCycle](TwoPrimeWindows/FactorCycle.lean), [FactorPeriod](TwoPrimeWindows/FactorPeriod.lean) |
| Matching lower bounds | [FactorLower](TwoPrimeWindows/FactorLower.lean), [FactorFine](TwoPrimeWindows/FactorFine.lean) |
| The two costs, finite errors and strict separation | [FactorCost](TwoPrimeWindows/FactorCost.lean), [FactorAccuracy](TwoPrimeWindows/FactorAccuracy.lean) |

The finite inequalities, including their constants, are Lean theorems. The limit and the asymptotic table are direct consequences. This addresses the correction problem defined above. Sharp lower-order terms and finite optima remain open here.
