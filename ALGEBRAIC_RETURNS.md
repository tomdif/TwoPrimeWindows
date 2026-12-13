# How often must algebraic profiles succeed?

[Gap law](GAP_LAW.md) · [Main paper](output/pdf/Two_Prime_Windows.pdf) · [Graph parameters](checks/gap_structure.txt)

An infinite recurrence statement leaves open the possibility of very long waits. Algebraic local components give a stronger conclusion. The key quantitative input here is [Bugeaud and Evertse, Theorem 5.1](https://arxiv.org/pdf/0709.1560#page=8). Everything that transfers that estimate to these windows is proved below.

## Theorem 2. Few scales with few hits

Use a fixed open-cell test for base $B$ as in the [gap law](GAP_LAW.md), with only simple cyclic components in the bad graph. Let $M$ be its cycle multiplier. Assume every component $x_\ell\in\mathbb Z_\ell$ for primes $\ell\mid B$ is algebraic over $\mathbb Q$, and $Mx$ is not an ordinary integer. The components need not be embeddings of a single algebraic number.

Write $H_m$ for the number of successes at $2^m\le n<2^{m+1}$. For all $T\ge1$,
$$
                 \boxed{\#\{m\ge0:H_m\le T\}\ll T^2\log(2T).}
$$
The constant depends on the profile and the fixed test, independently of the range of scales inspected. In particular the number of successes in a doubling interval tends to infinity. With natural logarithms, the cumulative count satisfies
$$
             \#\{n\le N:n\text{ succeeds}\}
                   \gg\frac{(\log N)^{3/2}}{\sqrt{\log\log N}}
$$
for large $N$. In fact the successive hit indices satisfy $n_{i+1}/n_i\to1$. All 19 sharp squares satisfy the graph hypothesis.

In the other direction, for a profile with $Mx$ nonintegral, infinitely many hit gaps occupying a fixed positive fraction of their starting index certify that some local component is transcendental. An excess of scales with too few hits gives another such criterion.

## Theorem 3. The same bound in any fixed number of directions

Let $b_1,\ldots,b_d\ge2$ be integers with product $B$. Use the same successful cells as above, now at the phase of the least residue modulo
$$
                         q(\mathbf i)=\prod_{a=1}^d b_a^{i_a}
$$
divided by $q(\mathbf i)$. Increasing all coordinates by one multiplies this modulus by $B$, so the same graph controls each such diagonal.

Let $H_m^{(d)}$ count successes in the region
$$
         2^m\le i_d<2^{m+1},\qquad
         \lfloor i_d/2\rfloor\le i_a\le i_d\quad(a<d).
$$
Under the same hypotheses,
$$
        \boxed{\#\{m\ge0:H_m^{(d)}\le T\,2^{(d-1)m}\}
                            \ll T^2\log(2T).}                         \tag{A}
$$
It counts exponent vectors. Distinct vectors may give the same modulus when the factors are dependent.

For $d=2$, $b_1=2,b_2=p$, the successes of a two-prime square test are exactly the upper corners of successful squares. Consequently:

* Every sufficiently large dyadic region contains more than $C\,2^m$ successful squares for **each fixed** $C$.
* Infinitely many such regions contain $\gg 2^m\sqrt{m/\log m}$ successful squares.
* Both conclusions hold for pairwise disjoint windows, with constants depending on the side. In a fixed finite grid of candidate corners, greedily taking one window removes at most $(2w+1)^2$ candidates, including itself.

Thus for algebraic inputs every deletion of $O(N)$ sites from $[0,N]^2$ still leaves intact successful squares for all sufficiently large $N$. Indeed choose $2^{m+1}\le N<2^{m+2}$. For large $m$ all windows from that region fit in the box and each deletion spoils at most one of a disjoint family.

## Proof

### Changes on rays

For $a<d$, take $\theta_a\in[1/2,1]$ and put $\theta_d=1$. Along a ray let
$$
 q_n=\prod_a b_a^{\lfloor\theta_a n\rfloor},\quad
 W=\prod_a b_a^{\theta_a},\quad
 w_\ell=\sum_a\theta_a v_\ell(b_a).
$$
Thus $\sqrt B\le W\le B$, $W^n/B\le q_n\le W^n$ and $q_n\mid q_{n+1}$, with quotient at most $B$. Also
$$
 v_\ell(q_n)\ge n w_\ell-v_\ell(B)\ge(n-2)w_\ell,\quad
                \sum_{\ell\mid B} w_\ell\log\ell=\log W .
$$
Prime-indexed sums and products here use only the distinct prime factors of $B$.

Set $\beta=Mx$, and let $z_n$ be its centered representative in $[-q_n/2,q_n/2)$. Set $q_0=1,z_0=0$. The positive change times $t$, where $z_t\ne z_{t-1}$, are infinite and the integers $z_t$ are distinct, by nesting. Write $t'$ for the next change after $t$. The first change time is bounded uniformly in the ray because $\beta\ne0$ and $q_n$ is a multiple of $B^{\lfloor n/2\rfloor}$.

### Quantitative approximation input

For every $0<\delta\le1$ the number of changes satisfying
$$
                         t'\ge(1+\delta)t+3
$$
is $O(\delta^{-3}\log(2/\delta))$, uniformly in the ray.

To check this, take the vector $(z_t,1)$. Use the linear forms $X,Y$ at infinity and $X-\beta_\ell Y,Y$ at the finite primes $\ell\mid B$. For each finite prime choose the algebraic coefficient with the embedding giving its specified local value. All determinants are one. Set $\Psi(z_t,1)=W^t$, permissible because these vectors are distinct, and define $\Psi=1$ elsewhere. The exponents for the two forms are
$$
             (1,0)\text{ at infinity},\qquad
             (-(1+\delta)w_\ell\log\ell/\log W,0)
                           \text{ at }\ell .
$$
Their sum is $-\delta$. The real bounds hold because $|z_t|\le q_t/2$. The local bounds follow from agreement through $q_{t'-1}$ and $v_\ell(q_{t'-1})\ge(t'-3)w_\ell$.

This is dimension two of [Bugeaud and Evertse, *On two notions of complexity of algebraic numbers*, Theorem 5.1](https://arxiv.org/pdf/0709.1560#page=8). To see the dependence explicitly, let $R$ bound the number of distinct forms, $D$ their coefficient field degrees and $H\ge1$ their inhomogeneous heights, with $R\ge2$. The vectors above the height cutoff $\max(2H,2^{4/\delta})$ lie in at most
$$
   2^{32}(1+\delta^{-1})^3
           \log(2RD)\log\big((1+\delta^{-1})\log(2RD)\big)
$$
proper linear subspaces. Each meets the line $Y=1$ in at most one point. The cutoff excludes at most $\log(\max(2H,2^{4/\delta}))/\log(\sqrt B)$ positive change indices. The forms are fixed, so every constant is uniform as $\theta$ varies.

### From exceptional jumps to exceptional scales

Let $h_t=(t'-t-3)_+/t$. These numbers are uniformly bounded. To verify it take a nonzero integral polynomial $P$ vanishing at all the local $\beta_\ell$, for instance the product of their minimal polynomials with denominators cleared. If $P(z_t)\ne0$, the congruences give
$$
           W^{t'-1}/B\le q_{t'-1}\le |P(z_t)|
                      \le \|P\|_1 W^{t\deg P}.
$$
Here $\|P\|_1$ is the sum of absolute coefficients. Each integer root $z$ of $P$ differs from $\beta$ in some component, so $B^{\lfloor(t'-1)/2\rfloor}\mid\beta-z$ bounds $t'$ there as well. This proves $t'/t\le C_0$ with a common constant.

The preceding subspace estimate gives
$$
          \#\{t:h_t\ge\delta\}\ll\delta^{-3}\log(2/\delta)
                        \quad(0<\delta\le1).
$$
Therefore, uniformly in the ray,
$$
      \sum_{h_t\ge\delta} h_t
         \ll \delta^{-2}\log(2/\delta).                               \tag{B}
$$
Indeed the sum is $\delta$ times the count plus the integral of the counting function from $\delta$ to $C_0$. Use the bound at 1 on the part beyond 1.

Consider the disjoint log intervals $[m\log 2,(m+1)\log 2)$. A scale with at most $A\ge1$ changes intersects at most $A+1$ change intervals $[\log t,\log t')$ in positive length once we are past the first change. Take $\delta=\log(2)/(8(A+1))$. Discard scales starting with $2^m\le 3C_0/\delta$ and those at or before the first change, costing $O(\log(2A))$ scales. For every intersecting interval now $t\ge 3/\delta$. Thus
$$
       \log(t'/t)\le 3/t+h_t\le\delta+h_t.
$$
On any scale with at most $A$ changes the intervals with $h_t<\delta$ cover length at most $2(A+1)\delta$, less than half the scale. The other intervals must supply at least $\log(2)/2$. Their total available length, counting **all** scales just once, is at most $2\sum_{h_t\ge\delta}h_t$. By (B),
$$
  \#\{m:\text{at most }A\text{ changes in }[2^m,2^{m+1})\}
                  \ll A^2\log(2A).                                    \tag{C}
$$
This bound counts exceptional scale indices. It does not bound the location of the last exceptional scale.

### From rays to the grid

Call a site large when its phase $y$ satisfies $\|My\|\ge1/(2B)$. Every change on a ray produces a large site at that row. Indeed the new centered representative differs from the old by a nonzero multiple of $q_{t-1}$, so its magnitude is at least $q_{t-1}/2\ge q_t/(2B)$.

Conversely, on a diagonal with all coordinates increasing by one at each step, a failed stretch contains at most a fixed number $C_1$ of large sites. This follows from the [cycle estimate](GAP_LAW.md#2-what-a-cycle-forces). After $d_1$ steps on a cycle, $\|My\|\le M B^{-d_1}$. Choose $B^{d_1}>2BM$ and take $C_1=|V|+kd_1$. Endpoints have disappeared throughout every sufficiently large region because $\min i_a\to\infty$ there and $Sx\ne0$.

In the region defining $H_m^{(d)}$, each diagonal is an interval. Indeed its coordinate differences $i_d-i_a\ge0$ are fixed and the lower bounds on $i_a$ become lower bounds on $i_d$. There are $O(2^{(d-1)m})$ diagonals. Splitting each at its successes shows that the total number of large sites is
$$
                       O(H_m^{(d)}+2^{(d-1)m}).
$$
For $d=1$ this and (C) already give Theorem 2's exceptional-scale estimate.

For $d>1$ give the free $\theta_a$ independent uniform distributions on $[1/2,1]$. At row $n$ the probability of visiting any particular site is at most $(2/n)^{d-1}$, since every free coordinate specifies an interval of length at most $1/n$. The phases and the event of a change are measurable, depending at each finite time on finitely many floors. If $H_m^{(d)}\le T2^{(d-1)m}$, the expected number of changes on the ray in this scale is $O(T)$. By Markov's inequality at least half the rays have at most $C_2 T$ changes, with $C_2$ fixed independently of $m,T$.

Sum this last probability over the exceptional scales. By (C) every single ray contributes to at most $O(T^2\log(2T))$ of them. Interchanging the sum and integral proves (A).

### Consequences and scope

Among the first $J$ dyadic scales, take $T=c\sqrt{J/\log(2J)}$. For sufficiently small fixed $c>0$, (A) leaves at least half the scales above this threshold. Setting $J=\lfloor\log_2 N\rfloor$ proves the claimed cumulative bound for $d=1$ and gives the stated infinitely-often bound in dimension two. The same argument works with the normalization $2^{(d-1)m}$ in all dimensions.

Finally (B) implies $h_t\to0$ on the single ray $q_n=B^n$. By the [gap law](GAP_LAW.md) this gives $\mu_B(Mx)=1$ and $G(x)=1$, hence the ratio limit. The same diagonal count applies to any rigid middle-third strip. The finite interval comparison for strips makes the centered representative of $x$ constant throughout each late failed run, so use $M=1$ and count changes directly.

These are written deductions using a published quantitative theorem. The size bound for the set of bad scales gives no effective index after which every scale is good. The constants can be very large. The proof does not give positive lower density of successful rows.
