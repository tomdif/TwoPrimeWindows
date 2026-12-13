# The price of choosing correction positions in advance

[The correction problem](COMPLETION.md) · [Several circles](FACTORS.md) · [Lean comparison](TwoPrimeWindows/FactorGap.lean) · [Inverse theorem](SPECTRUM.md) · [Cost calculator](scripts/costs.py) · [Constructor](scripts/scalar.py) · [Checks](checks/scalar.txt)

**How much does it cost to use one set of positions at every length?** On one circle with the final list of points known, the worst cost is [exactly the same](COMPLETION.md#8-the-exact-prefix-law-on-one-circle) for one length and for all prefixes. Allow a choice between the endpoints of each step *after* the positions are fixed. Now the cost of covering all lengths grows by at least $b-25$ positions for **every** set of integer multipliers with maximum $b\ge5$ and minimum at least two.

For the full set $\{2,\ldots,b\}$, the cost at one specified length is $F$, the cost of covering every prefix is $H$, and
$$
      F=\frac{2b^2-b}{3}+O(1),\qquad
      H=\frac{35b^2}{48}+O(1),\qquad
      H-F=\frac{b^2}{16}+\frac b3+O(1).
$$
The ratio tends to $35/32$. Other sets can realize any order of growth between a linear and a quadratic difference. The finite bounds below explain which feature of the set decides the scale.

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

**Theorem.** For $b\ge5$ put
$$
 X=(b^2-b)/3,\qquad Y=b^2/3,\qquad
 F_0=2X+\frac{(\rho-1)b}{3},\qquad H_0=c_* Y.
$$
Under each of the three rules,
$$
 \boxed{\quad F_0-7 < F\le F_0+13,\qquad H_0-11\le H\le H_0+11.\quad}
$$
The errors are uniform as the multiplier set varies. The upper bounds use the modular rule and the lower bounds use only endpoints. Here are some consequences.

* For one length, retaining just $l,b$ as allowed multipliers and restricting the choices to endpoints decreases the worst budget by at most **19 positions**. Both costs are integers in an interval of length 20 open on the left.
* For all prefixes, keeping $l,h,b$ for any maximizing $h$, again with endpoints only, costs at most **22 positions** in the same comparison.
* Put $\Delta=H-F$ and $\Delta_0=(c_*-2)Y+(3-\rho)b/3$. Then
$$
               \Delta_0-24\le\Delta<\Delta_0+18.
$$
This still holds if the two budgets use different rules and if the fixed-length problem uses any multiplier set with the same extremes. In particular, adding doubling to $\{b\}$ raises **each** budget by $b/3+O(1)$.

For example, these are inclusive integer intervals from [the calculator](scripts/costs.py). The budget at one length hardly distinguishes the middle three sets with minimum two. Their prefix budgets are separated by hundreds of positions.

| Allowed multipliers | $F$ | $H$ | $H-F$ |
|---|---:|---:|---:|
| $100$ | 6594–6613 | 6689–6710 | 76–116 |
| $2,100$ | 6627–6646 | 6721–6742 | 75–115 |
| $2,10,100$ | 6627–6646 | 7132–7153 | 486–526 |
| $2,5,100$ or all of $2,\ldots,100$ | 6627–6646 | 7281–7302 | 635–675 |
| $10,100$ | 6597–6616 | 6923–6944 | 307–347 |

### Which multipliers matter?

For $2\le u<v$ the sign of $c(l,u)-c(l,v)$ is the sign of
$$
                    (u-2)(v-2)-6-\rho .
$$
To see this, clear the two positive denominators and divide by $\rho(v-u)$. Since $1<\rho\le2$, the smaller multiplier wins or ties precisely when $(u-2)(v-2)\ge8$. Equality of rates requires $l=2$ and product eight, giving the pairs $3,10$ and $4,6$. The rate increases up to five and decreases thereafter on integer arguments. Compare just the largest available step below five with the smallest at or above five, ignoring an empty side.

In the full interval this gives $c_*=c(2,5)=35/16$, also the universal maximum. For fixed $h\ge2$, $c(l,h)$ increases weakly with $\rho$. It follows that
$$
     b^2/16+b/3-24\le H-F < b^2/16+b/3+18
$$
for the full interval. In particular $H>F$ for $b\ge18$. For the general case use
$$
 (c(l,b)-2)Y=\frac{\rho b}{3}-
     \frac{\rho b(3b+\rho)}{3(b^2+b+\rho)}.
$$
The fraction subtracted is in $[0,2)$, so
$$
 b+(c_*-c(l,b))Y-26 < H-F < b+(c_*-c(l,b))Y+18.
$$
Integrality gives $H-F\ge b-25$, including for a single multiplier. The cutoffs 18 and 26 suffice for strict separation. We do not assert they are least possible.

### Every scale from linear to quadratic

Write $m=\min\{a\in\mathcal A:a\ge3\}$. The [scale theorem](TwoPrimeWindows/FactorGrowth.lean) gives
$$
  \frac{b^2}{9m}+\frac b3 \le \Delta_0\le\frac{b^2}{m}.
$$
Indeed $c_*\ge c(l,m)\ge c(m,m)=2+(m-2)/m^2$. If $h$ maximizes the rate then $h\ge m$ because $c(l,b)>2$. Thus
$$
                \frac13 \le m(c_*-2)\le h(c_*-2)\le\rho .
$$
Use $m\le b$ and $1\le\rho\le2$ in the expression for $\Delta_0$. Both factors in the scale bound are sharp in the limit. For $\{3,b\}$ the maximizer is three for $b\ge10$, giving $m\Delta/b^2\to1/9$. The singleton $\{b\}$ gives limit one.

In particular $\Delta=\Theta(b^2/m)$ uniformly as $b\to\infty$. Taking $m=\max(3,\lfloor b^\alpha\rfloor)$, $0\le\alpha\le1$, in the pair $\{m,b\}$ realizes every power $b^{2-\alpha}$. Once $m\ge5$, it is a maximizer. Both centers then depend only on $m,b$ and whether doubling is allowed.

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

For a nonempty word use $m=n-1$ as the terminal index. Write $S=\sum_{i\in E}w_i$ and $U=\sum_{j\in W}w_j$. Put $r=L_0/(b^2+1)\in[1,3/2]$. We will use the [count for consecutive marks](#counting-consecutive-marks) below. A mark followed by weight less than one weighs at least $r$.

Put $k=|E|$, let $t$ count the marks followed by weight less than one and put $d=k+t$. The marks and their successors, apart from the terminal position, cost at most $d$. Also
$$
                    S\ge k+(r-1)t\ge rd/2.
$$
There are $t$ or $t+1$ maximal runs of consecutive marks. The possible extra run reaches $m-1$ with $w_m\ge1$. Except for a run starting at zero, every run has a distinct unmarked predecessor. Each such predecessor has weight at least $1/b$, since $w_i\ge(b+1)t_{i+1}$ and $w_{i+1}\le L_0t_{i+1}$.

Let $Q=\lfloor 2X+3\rfloor$. If any set of at most $Q+1$ positions has weight greater than $T$, take it and finish. Sorting weights in decreasing order suffices to decide this. Otherwise $k\le Q$, since $Q>T$. In fact $d\le Q$. If $d>Q$, we can take the $k$ marks and $Q-k\le t-1$ unmarked predecessors. Then
$$
 T\ \ge\ S+(Q-k)/b
 \ \ge\ (r-1/b)d/2+Q/b
 \ >\ (r+1/b)Q/2.
$$
The middle inequality uses $t\le k$ and $r+1/b\le2$. This contradicts
$$
           \frac{2T}{r+1/b}-2X=
           \frac{2b(3b^2+1)}{3(b^3+2b^2+1)} < 2.
$$
Now $|W|\le t+1$ gives $S+U\le T$ by testing $E\cup W$. Use the common construction with $\lceil(\rho-1)U\rceil$ positions from $W$, possible because every $w_j$ there is below one. Each following weight is at least one. The remaining sum in (1) is at most $S+U+2\le T+2$. After the adjustment the cost is at most
$$
                  d+(\rho-1)(T-S)+9 .
$$
Here three positions pay for boundaries, one for rounding and five for the adjustment. Substitute $S\ge rd/2$, use $1-(\rho-1)r/2\ge0$ and $d\le2X+3$, then use
$$
                T-rX=\frac b3+\frac{2b^2}{3(b^2+1)} .
$$
This proves $F\le F_0+13$. The empty word needs no positions.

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

Choose $h\in\mathcal A$. Use $L$ copies of $l$ followed by $h,b,b$ and repeat. Here $L$ is a separate parameter from $L_0$. Take
$$
   x_0=\frac1{h l^L b^2-1},\qquad
   \eta=\frac1{h l^L},\qquad
   z=\frac1{b^2-\eta},\qquad K=\frac1{3z}.
$$
The orbit returns modulo one after $L+3$ steps, since $b^2 z=1+\eta z$. Given $P$, at selected positions use the smaller of the two endpoint representatives. At omitted positions start with the larger, with some changes specified below. In units of $z$, one period is as follows.

| Position in the period | Selected | Omitted |
|---|---:|---:|
| $0\le i<L$ | $l^i\eta$ | $l^{i+1}\eta$ |
| $L$ | $1/h$ | $1$ |
| $L+1$ | $1$ | $b$ |
| $L+2$ | $\eta$ | $b$ |

Let $G_j$ be the selected total in the first $j$ full periods, measured in these units. Let $p$ count all positions in $P$ of types $L+1,L+2$ and $q$ the others, including any positions after the prefix. Write $M=p+q$. The two final types will be called large. If no positions are selected, the small positions contribute
$$
           D=1+\rho(1/h-\eta)
$$
per period, by geometric summation. For the total $E_j$ of the omitted column and the selected total we have
$$
  E_j\ge jD-q+b\max(0,2j-p),\qquad
  G_j\le j(1+\eta)+q/h .                                     \tag{2}
$$
Indeed one selection of a small type removes at most one and gains at most $1/h$. The large types contribute at most $1+\eta$ to the selected column per period. In either lower test take $L=2\lceil\log_l b\rceil$, so that $b^2\eta\le1/h$. Also $K=Y-\eta/3$.

### A signed obstruction

Suppose $G_j\le K-a$ and two subsets of the omitted positions have total weights differing by a number in $[K,K+a]$ for a single choice of the endpoints. Take the positive subset together with **all** selected positions of the prefix as the target. Use the negative subset as the prescribed exterior. For any correction the target minus the answer is in $[K,2K]$ in units of $z$. This puts the error in the closed middle third, contradicting the strict radius.

Use $a=1$ and suppose $E_j\ge K$. Start with $t=\lfloor(b+1)/3\rfloor$ omitted large positions of value $b$. The two differences $K-tb$ and $tb-K-1$ are at most $b/3$. At every remaining omitted position take the largest available value at most one. This is the omitted column on small types and the selected column on large types. If these remaining weights sum to at least $b/3$, we can force failure.

* If $tb<K$, add terms until reaching $K$.
* If $tb>K+1$, subtract terms until reaching or crossing $K+1$ from above.
* Otherwise $tb$ is already in the desired interval.

The last term of either adjustment weighs at most one. If fewer than $t$ large positions are available, use them all. Their total is then below $K$. The remaining small weights suffice to reach $K$ since $E_j\ge K$. This proves, in particular, that if $P$ works and $G_j\le K-1$, then
$$
            E_j<K\quad\text{or the omitted small types contribute less than }b/3 .
                                                                    \tag{3}
$$

### Lower bound at a specified length

Use $h=b$, so only the two extreme multipliers are needed. Take $j=\lfloor X-1\rfloor$. Since $3X$ is an integer,
$$
            X-5/3\le j\le X-1,\qquad t\le j,\qquad 3j\le b^2.
$$
Suppose $M\le F_0-7$. Only one position per period can gain more than $1/b$, so
$$
          bG_j\le M+(b-1)j\le b(K-1).
$$
For the last inequality substitute $M\le2X+(\rho-1)b/3-7$, $j\le X-1$ and use $\rho\le2,\ b\eta\le1$. We also have
$$
              jD\ge X+\rho b/3-10/3.
$$
Indeed $j\rho\eta\le1/3$ and $\rho j/b\ge\rho b/3-4/3$. Thus (2) gives $E_j\ge jD+2j-M\ge Y$, since $b\max(0,2j-p)\ge2j-p$.

It remains to ensure enough weight for the signed adjustment if at least $t$ large positions are available. Take as many of type $L+2$ as possible first. With $J$ the resulting set of $t$ positions, $P\cup J$ contains at least $t$ positions of type $L+2$ in the test. Indeed, either all $t$ choices have that type, or every one of the $j$ positions of that type lies in the union.

The largest values at most one sum to $j(D+1+\eta)$ before any removals. Removing $P\cup J$ costs at most $M+t\eta$, since the type $L+2$ value is $\eta$. The remainder is at least $j(D+1)-M\ge b/3$. The signed obstruction now applies in every case, proving $M>F_0-7$.

### Lower bound when every prefix must work

Now use a maximizing $h$. Then $h\ge3$, since $c(l,b)>2=c(l,2)$. We have $1\le D\le5/3$. Use only the first $b^2$ period boundaries. For $a=1$ and $a=2b/3+\eta/3$ take the last boundary before $G_n$ first exceeds $K-a$, or the final boundary if it never does. In both cases
$$
       G_n\le K-a,\qquad nD\ge Y-a-\eta/3-1/6-D .
$$
To see the second inequality in the crossing case, sum the selected column. Then $K-a<G_{n+1}\le(n+1)(D+2\eta)$. Also $D+2\eta\ge1+1/h\ge4/h$, so $2\eta Y\le(D+2\eta)/6$. Multiply the crossing inequality by $D/(D+2\eta)$, losing at most $1/6$ on the left.

Call the two boundary indices $j,k$ respectively. We have $2\eta/3\le1/30$, so
$$
            jD\ge Y-6/5-D,\qquad kD\ge Y-2b/3-1/5-D .
$$
At the second boundary there must be fewer than $\lceil b/3\rceil$ omitted large positions. Otherwise taking just that many gives a total in $[K,K+2b/3+\eta/3]$, a forbidden value. Consequently $p\ge2k-(b-1)/3$.

Use (3) at the first boundary.

**When $E_j<K$**, put $d=\max(0,2j-p)$. At least $d$ large positions have been omitted. Therefore
$$
        bd+jD-q<K,\qquad p\ge2j-d .
$$
Since $j\rho\eta\le1$, we get
$$
 M\ge (3+\rho/h)j-Y-1+(b-1)d.                              \tag{4}
$$
If $j=b^2$ then $p\ge2b^2-b/3$ already suffices. Otherwise $G_{j+1}>K-1$, so by (2) and $(j+1)\eta\le1/2$ we have $q\ge h(Y-3-j)$. Hence
$$
 M\ge h(Y-3)-(h-2)j-d.                                    \tag{5}
$$
Multiply (4) by $h(h-2)$ and (5) by $3h+\rho$. The $j$-terms cancel. The remaining coefficient of $d$ is nonnegative, since $h(h-2)(b-1)\ge3h+\rho$. The coefficient of $M$ is $h^2+h+\rho$, and the total constant lost is
$$
        h(h-2)+3h(3h+\rho)\le10(h^2+h+\rho).
$$
Consequently $M\ge c(l,h)Y-10$.

**When the omitted small types contribute less than $b/3$**, there is at most one small term per period exceeding $1/3$, namely type $L$. Selecting $q$ small positions removes at most $(q+2j)/3$ of the original $jD$. Hence
$$
        q\ge(3D-2)j-b,\qquad p\ge2k-(b-1)/3 .
$$
Multiply their sum by $D$ and use the two boundary estimates to get
$$
          MD\ge 3YD-(4b/3+49/15)D-3D^2-(4b/3-2).
$$
On $1\le D\le5/3$ we have $3D^2+4b/3-2\le(4b/3+17/15)D$. Check the two endpoints and use convexity. Thus
$$
          M\ge3Y-8b/3-22/5\ge c_*Y-11.
$$
The last step uses $c_*\le35/16$ and $13b^2/48-8b/3+33/5\ge0$, by completing the square. Every adverse choice used only endpoints, and one orbit provided all boundaries in the test.

## 7. Reproduce the results

The constructor accepts a numerator, a positive denominator and the multiplier list, including the last step. Its optional `--fixed` flag serves just the final length. The output uses zero-based indices. No divisor choices are supplied.

```sh
python3 -B scripts/costs.py 2 5 100
python3 -B scripts/scalar.py 1 99999 2 2 2 2 2 5 7 7 3 2 5 5 3
python3 -B scripts/check_scalar.py
```

The second command returns $\{0,7,8,9,10,11,12\}$. The [checker](scripts/check_scalar.py) compares every character with bounded multiples on small two-dimensional tori, independently tests the worst signed modular choices for the constructed sets, checks 9,375 joint rounding instances and verifies actual adverse words against every possible correction on small periodic instances. It tests the integer comparison and the budget intervals on all 8,184 admissible subsets of the multipliers 2 through 14. For the fixed-length lower bound it constructs 48 witnesses against proposed sets just below the guarantee. Sixteen use a nonempty prescribed exterior. The larger examples report sizes of valid sets, with no assertion of exact finite optimality. See the [full output](checks/scalar.txt).

| Claim | Lean source |
|---|---|
| Character comparison and torsion | [FactorDual](TwoPrimeWindows/FactorDual.lean) |
| The envelope for all intermediate points | [FactorCircle](TwoPrimeWindows/FactorCircle.lean) |
| Runs, rounding and strict inequalities | [FactorWeights](TwoPrimeWindows/FactorWeights.lean), [FactorRounding](TwoPrimeWindows/FactorRounding.lean), [FactorMasks](TwoPrimeWindows/FactorMasks.lean), [FactorFractional](TwoPrimeWindows/FactorFractional.lean) |
| Upper bounds, including one set on the infinite orbit | [FactorUpper](TwoPrimeWindows/FactorUpper.lean), [FactorRates](TwoPrimeWindows/FactorRates.lean), [FactorTight](TwoPrimeWindows/FactorTight.lean) |
| Adverse words and periodic examples | [FactorObstruction](TwoPrimeWindows/FactorObstruction.lean), [FactorCycle](TwoPrimeWindows/FactorCycle.lean), [FactorPeriod](TwoPrimeWindows/FactorPeriod.lean) |
| Specified length, upper bound | [FactorPrior](TwoPrimeWindows/FactorPrior.lean), [FactorSpecified](TwoPrimeWindows/FactorSpecified.lean) |
| Specified length, lower bound | [FactorAdjust](TwoPrimeWindows/FactorAdjust.lean), [FactorReserve](TwoPrimeWindows/FactorReserve.lean), [FactorLength](TwoPrimeWindows/FactorLength.lean) |
| Prefix crossing bounds | [FactorLower](TwoPrimeWindows/FactorLower.lean), [FactorFine](TwoPrimeWindows/FactorFine.lean) |
| Definition of the budgets and upper prefix estimate | [FactorCost](TwoPrimeWindows/FactorCost.lean), [FactorAccuracy](TwoPrimeWindows/FactorAccuracy.lean) |
| Fixed interval and two-step reduction | [FactorWindow](TwoPrimeWindows/FactorWindow.lean) |
| Two prefix counts and the eleven-position error | [FactorNearest](TwoPrimeWindows/FactorNearest.lean), [FactorEleven](TwoPrimeWindows/FactorEleven.lean) |
| Comparison, strict separation and gap scale | [FactorGap](TwoPrimeWindows/FactorGap.lean), [FactorPeak](TwoPrimeWindows/FactorPeak.lean), [FactorGrowth](TwoPrimeWindows/FactorGrowth.lean) |

The finite inequalities are Lean theorems. The limits and examples of intermediate growth follow by substitution. The exact integer optima and the smallest separation thresholds remain open here.
