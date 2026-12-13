# How the shape of a schedule affects its cost

[Sampling theorem](OPTIMAL_SAMPLING.md) · [Unbounded surplus](SECOND_ORDER.md) · [Lean declarations](TwoPrimeWindows.lean)

Fix an integer $s\ge3$. Use the open interval $(1/s,1-1/s)$ and count distinct tested moduli. We prove a **sharp second-order result for a class of schedules**. The optimal rate for unrestricted schedules remains open. The [tree construction](TREE.md) achieves a smaller, cube-root overhead under the weaker bound on the average number of extra tests. When that bound is dropped, the [two-chain construction](PAIRED.md) achieves $O_s(\log\log X)$ surplus.

A **cut** is a tested modulus divisible by every smaller tested modulus. It is the least common multiple of the tests through that point. Write $J(X)$ for the number of cuts through $X$. For two cuts $A<p$, write
$$
   e(A,p)=\#\{q\in\mathcal Q:A<q\le p,\ p\ne q s^i\text{ for all integers }i\ge0\}.
$$
These are exactly the tests in that block outside the descending chain $p,p/s,p/s^2,\ldots$. We impose no restriction on where the extra tests lie in the block.

**Stronger rate results.** The [near-quadratic return theorem](QUADRATIC.md#8-cost-at-cuts) replaces the exponential moment in result 3 below by a bounded average of $e_j^2\log^4(2+e_j)$. Under just a first moment bound, it gives a cube-root lower bound up to logarithmic factors.

**A separate sharp order.** With a cut in every sufficiently late interval $(X,X^L]$ for fixed integer $L\ge2$, the optimal surplus has order $\log\log X$. This [matching bound](POWER_GAPS.md) replaces any restriction on the lists between cuts by a growth condition on selected cuts.

## Three results

1. **Every cut costs something.** If the schedule recognizes the integers and $\sum_{q\in\mathcal Q}1/q<\infty$, then
$$
             N(X)-\log_s X\ \ge\
             J(X)\log_s\!\frac{s}{s-1}-O_{\mathcal Q,s}(1).
$$
2. **Acquiring powers of the base costs tests.** For any recognizing schedule and all sufficiently late cuts $A<p$,
$$
              A s^v\mid p\quad\Longrightarrow\quad v+1\le s^{e(A,p)} .
$$
Here $v$ is a nonnegative integer. No summability or primality assumption is needed. In particular a pure chain cannot add even one factor of $s$.
3. **A sharp rate.** Suppose $s$ is a prime power. The schedule admits an increasing unbounded sequence of cuts $P_j$ with
$$
                  \sum_{j=1}^n s^{e(P_{j-1},P_j)}=O(n).                  \tag{1}
$$
Then recognition implies
$$
        N(X)-\log_s X=\Omega_{\mathcal Q,s}\!\left(\sqrt{\log X}\right).
$$
There is an explicit recognizing schedule satisfying (1) with a matching upper bound for **every** sufficiently large $X$. The cuts chosen in (1) need not be all the cuts. Boundedly many extra tests in each block suffice for (1). The construction below allows occasional longer lists.

We prove the two lower bounds on the weaker hypothesis that the only profiles passing **every** test are ordinary integers. The construction achieves recognition by **eventual** avoidance.

## 1. What happens at a cut

Use the isolated integer $a$ and isolating modulus $M$ from the [proof of the second-order theorem](SECOND_ORDER.md#step-1-an-isolated-integer). A rigid schedule determines every congruence. Indeed, if no initial least common multiple is divisible by a given $m$, each prefix has an integer vanishing on the prefix but nonzero modulo $m$. Compactness produces a profile with those properties for the entire schedule. It must be an ordinary integer divisible by arbitrarily large integers, hence zero. This contradicts its residue at $m$. In particular every sufficiently late cut is divisible by any fixed $m$.

At a cut $p$ divisible by $M$, suppose an integer passes every test through $p$ and agrees with $a$ modulo $M$. Take its representative $z$ with $s|z|\le p$. It passes all earlier tests by divisibility and all later tests by size. Hence $z=a$. This gives the finite witness of [Step 2](SECOND_ORDER.md#step-2-a-finite-witness-for-one-strict-saving) **at $p$ itself**. The sign at the distinguished coordinate is chosen as there.

Consequently we can distinguish every sufficiently late cut through $X$ at once, in increasing order. The finite packing estimate gives
$$
      Xs^k<4sM(s-1)^k s^{N(X)},\qquad k=J(X)-O(1).
$$
Here we take the cutoff so large that the sum of relative losses over the late moduli is at most $1/2$. Taking logarithms proves the first result.

## 2. The obstruction to acquiring powers

By symmetry choose $a\ge0$, replacing an isolated integer by its negative if necessary. Put $c=sa$. Take $A$ sufficiently late that $A\ge c$, $M\mid A$ and $s^c\mid A$. If $As^v\mid p$, write $p=Ds^v$, so $A\mid D$.

Consider the $v+1$ integers
$$
                  b_i=Ds^i,\qquad 0\le i\le v.
$$
For any $i<j$ try the integer $a+b_j-b_i$. It agrees with $a$ modulo $D$. Every test at a divisor of $D$ is passed. The other tests on the descending chain have the form $q=Ds^t$. There are three cases.

| Position of $t$ | Representative modulo $q$ | Why it passes |
|---|---|---|
| $t\le i$ | $a$ | $sa\le D\le q$ |
| $i<t\le j$ | $a-b_i$ | $0\le a\le b_i\le q/s$ |
| $j<t$ | $a+b_j-b_i$ | Between zero and $b_j\le q/s$ |

Any quotient $p/s^\ell$ with $\ell>v$ that is integral divides $D$. Thus every forward difference works on the entire chain. The direction matters at an endpoint.

**Extra tests.** Let $q\mid p$ with $q\nmid D$. There is a prime $r$ whose exponent in $q$ is greater than its exponent in $D$. Then $r\mid s$ and $r^c\mid\gcd(q,D)$. Thus $g=\gcd(q,D)\ge 2^c\ge c$.

At each extra test put $b_i/q$ modulo one into one of $s$ equal half-open cells. If $v+1>s^{e(A,p)}$, two shifts $b_i,b_j$ with $i<j$ have the same cell at **every** extra test. At a test not dividing $D$, the difference has a representative $z$ with $s|z|<q$. Both $q$ and $z$ are multiples of $g$. Hence
$$
                      q-s|z|\ge g\ge sa,\qquad s|z+a|\le q .
$$
All tests through $p$ are now passed. The cut property from Section 1 forces $a+b_j-b_i\equiv a\bmod p$, impossible since $0<b_j-b_i<p$.

## 3. From the two bounds to a square root

Suppose $s=r^u$ for a prime $r$ and $u\ge1$. Write $e_j=e(P_{j-1},P_j)$ and $m_j=\operatorname{ord}_r(P_j)$. As $P_{j-1}\mid P_j$, the second result implies, for all sufficiently large $j$,
$$
                m_j-m_{j-1}<u s^{e_j}.
$$
The prime power assumption makes this estimate additive along a sequence of blocks. By (1), $m_j=O(j)$. The block ending at $P_j$ has at most $1+\lfloor m_j/u\rfloor$ tests on the descending chain and $e_j$ others. Thus the block size is $O(j)$, since $e_j\le s^{e_j}=O(j)$.

It follows that $N(P_j)=O(j^2)$. Also $P_j\ge 2^j$ because the cuts increase by integral factors. The reciprocal sum is finite by comparison with $\sum_j j/2^j$. For $P_j\le X<P_{j+1}$, we therefore have
$$
           \log_s X\le N(X)+O(1)=O((j+1)^2),
           \qquad J(X)\ge j .
$$
The first result gives the asserted lower bound on the surplus.

More generally, put $H(n)=\sum_{j\le n}s^{e_j}$. The same reasoning gives $N(P_n)=O(n(1+H(n)))$. For example if $H(n)=O(n^\gamma)$ with $\gamma\ge1$, then the reciprocal sum is finite and the lower bound becomes $\Omega((\log X)^{1/(1+\gamma)})$.

## 4. A construction attaining the rate

We give a schedule for every integer $s\ge3$. Its blocks do not overlap, and only a short list is needed to start each one. The block lengths increase one at a time and restart at powers of two.

Let $b=\lceil\log_2 s\rceil$. Begin with $P_0=2$, tested. At step $k\ge1$ write $2^j\le k<2^{j+1}$, and put
$$
 d_k=k-2^j+1,\qquad
 w_k=\begin{cases}j+1&k=2^j,\\1&\text{otherwise},\end{cases}
 \qquad
 h_k=b+\left\lceil\log_2\frac{s w_k}{s-1}\right\rceil.
$$
Define
$$
 A_k=2^b s w_k P_{k-1},\qquad R_d=1+\frac{s^d-1}{s-1},\qquad
 P_k=R_{d_k} A_k .
$$
Append the two lists
$$
        A_k/2^i\quad(0\le i\le h_k),
        \qquad P_k/s^i\quad(0\le i<d_k).                              \tag{2}
$$

**Order and divisibility.** We have $w_k\le k$, and $s w_k/(s-1)\le 3k/2\le2^k$. Thus $h_k\le b+k\le1+bk$. The product defining $A_k$ supplies $2^{1+bk}s^k(j+1)!$ as a divisor. All divisions are exact. In fact every fixed modulus divides every sufficiently late term. For the first list this follows from $h_k\le1+bk$ and the factorial. For the second use $d_k\le k$.

The least term of the first list satisfies
$$
         \frac{s-1}{2}P_{k-1}<A_k/2^{h_k}\le(s-1)P_{k-1}.
$$
The strict inequality on the left puts the entire block above the preceding cut even at $s=3$. Since $R_d>s^{d-1}$, the second list is entirely above $A_k$. All entries through this block divide $P_k$, which is itself tested.

**Recognition.** Suppose only finitely many tests are positive. Eventually the negative tests are strict. An endpoint at a modulus $q$ and another at a multiple of $sq$ are incompatible, because the latter endpoint is zero modulo $q$. Every sufficiently late modulus is a multiple of $sq$ for fixed $q$.

The strict small representatives on each first list coincide. At $m,2m$ their difference is divisible by $m$ and has magnitude less than $3m/s\le m$. Write $a_k$ for the common integer. Then
$$
                  |a_k|< A_k/(s2^{h_k})\le (s-1)P_{k-1}/s .
$$
Start at any sufficiently late power of two, so $d_k=1$ and $|a_k|<A_k/s^{d_k}$. The [block lemma](OPTIMAL_SAMPLING.md#the-block-lemma) propagates this same integer to $P_k$.

At the next step $a_{k+1}$ agrees with $a_k$ modulo $P_k$, because $P_k\mid A_{k+1}$. Their sizes add to less than $P_k$, so they coincide. Since $A_{k+1}\ge s A_k$ and $d_{k+1}\le d_k+1$, the block lemma applies again. Induction and divisibility of the cuts by every fixed modulus prove recognition.

**Cost.** We have $e(P_{k-1},P_k)\le h_k+1$. At ordinary steps this is bounded in terms of $s$. At $k=2^j$ the value of $s^{h_k+1}$ is $O_s((j+1)^{\log_2 s})$. Summing over these exceptional steps costs a polynomial in $\log n$, so (1) holds.

The completed blocks through $n$ contribute
$$
       N(P_n)=\sum_{k\le n} d_k+O_s(n),\qquad
       \log_s P_n=\sum_{k\le n}d_k+O_s(n).
$$
The latter follows from $s^{d-1}<R_d\le s^d$ and the product formula. The sum of the lengths is $\Theta(n^2)$, as a full preceding interval of indices already contributes a triangular sum of this order. The next block contributes $O_s(n)$ tests and $O_s(n)$ to the logarithm. This proves $N(X)=\log_s X+O_s(\sqrt{\log X})$ for all $X$. The cut bound gives the matching lower estimate for this construction, including composite bases.

## 5. What is checked

- [CostCuts.lean](TwoPrimeWindows/CostCuts.lean) proves determination of every modulus and the cut bound in integer form.
- [CostPowers.lean](TwoPrimeWindows/CostPowers.lean) proves the estimate on the $v+1$ shifts, including their signs and endpoint cases.
- [CostValuation.lean](TwoPrimeWindows/CostValuation.lean) proves the full second result for arbitrary integer bases, without a summability hypothesis.
- The asymptotic deduction and the matching construction are written proofs. The propagation lemma used in the construction is [formalized separately](TwoPrimeWindows/RadixBlock.lean).
- The [exact checker](scripts/check_cuts.py) tests order, divisibility, cost and the shift inequalities. Its [recorded report](checks/cuts.txt) also covers the small finite problems used in the next note.

For base three the required number of extra tests is bounded below by a [finite covering problem](TERNARY.md) that can be stronger than $v+1\le3^e$. It leads to an exact criterion for improving the square root under an **average** bound on the number of extra tests.
