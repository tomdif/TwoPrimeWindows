# How many arbitrary patterns can hide a dependence?

[Main bound in Lean](TwoPrimeWindows/WordBound.lean) · [Fixed periods in Lean](TwoPrimeWindows/WordBinary.lean) · [Calculator](scripts/words.py) · [Independent checks](checks/words.txt) · [Consecutive blocks](PHASES.md)

For independent clocks with the same underlying prime, see the [exact threshold for products](REGISTERS.md) and the [overlap law](OVERLAP.md).

Take four patterns of zeroes and ones that repeat every 36 slots. Slide the four independently. It is possible for every single, pair and triple to have the same overlap under every shift, while the fourfold overlap takes **all three values 0, 1 and 2**. Five patterns cannot hide a dependence this way at period 36.

```sh
python3 -B scripts/words.py cycle 2 3 --hits 1
```

Here is a general answer. Let $N\ge2$ be a common period. The least period of each individual word may divide $N$ properly. Write

* $r=\omega(N)$ for the number of distinct prime factors,
* $t$ for the number whose squares divide $N$,
* $\Omega(N)=\sum_{p\mid N}v_p(N)$ for the number with multiplicity.

For a finite family $I$ of integer-valued words, a set of indices $J\subseteq I$ has joint sum
$$
C_J(a)=\sum_{x\bmod N}\ \prod_{i\in J}w_i(x+a_i).
$$
For binary words it counts slots where all the selected words are one. Say $J$ is *invariant* if $C_J$ is constant for all independent shifts. A *first failure* is a varying family every proper subfamily of which is invariant. Define $H(N)$ to be the largest possible size of a first failure among binary words of common period $N$.

**Theorem.** If any family of integer-valued words varies, some subfamily of size at most $2r$ varies. This bound is sharp as a function of $r$, already for binary words. For binary words at a fixed period,

$$
\boxed{\max(2,r+t)\le H(N)\le
  \min\{2r,\max(2,\Omega(N)),\max(2,r+t+\mathbf{1}_{2\mid N})\}.}
$$

In particular,

| Common period | Exact $H(N)$ |
|---|---:|
| Any prime power | 2 |
| Any odd or cube-free period | $\max(2,r+t)$ |
| Every prime factor occurs at least twice | $2r$ |
| $2p q^6$ for distinct odd primes $p,q$ | 5 |

The last line has $r+t=4$. **The extra one is sometimes necessary.** Section 5 determines the complete distribution in a five-word example. Which of the two possibilities occurs at the remaining even periods is open here.

## 1. A test using orders of frequencies

Fix a primitive $N$-th root of unity $\zeta$. A frequency $k$ is active in row $i$ if $\sum_x w_i(x)\zeta^{kx}\ne0$. Give it order $d=N/\gcd(k,N)$.

Fourier inversion in each shift makes the joint sum a sum of characters of the shift vector. Only tuples with $\sum_i k_i=0\bmod N$ remain after summing over time. Each remaining tuple has its own character and coefficient proportional to the product of the corresponding Fourier coefficients. Thus variation is equivalent to a zero-sum tuple of active frequencies with some frequency nonzero. Removing any zero frequencies gives a varying subfamily. In a first failure every frequency in such a tuple is nonzero.

All frequencies of the same order are active together. Multiplying a frequency by any unit modulo $N$ acts by a field automorphism on the value of the integer row polynomial at $\zeta^k$. The units act transitively on frequencies of a given order.

For a nonempty list of active orders $d_i>1$, put $e_{pi}=v_p(d_i)$. A zero-sum choice of representatives exists **exactly** when, at every prime with positive maximum $e_{pi}$,

* that maximum occurs at least twice for $p$ odd,
* it occurs an even number of times for $p=2$.

Indeed in the $p$-component of the cyclic group one can work with denominator $p^{\max_i e_{pi}}$. The terms at the maximum have unit numerators. All the others have numerators divisible by $p$. Reducing modulo $p$ gives necessity. For sufficiency, pair the top units as $1,-1$, using an initial triple $1,1,-2$ when an odd number is needed at an odd prime. Correct the sum of the lower terms by changing one top numerator by a multiple of $p$. The independent choices combine by the Chinese remainder theorem.

This is the local test for a unit-weighted zero sum. For its usual formulation see [Mondal, Paul and Paul, Observation 3.4 and following results](https://math.colgate.edu/~integers/y38/y38.pdf#page=5). We use the test to extract a *small* witness from a list already known to cancel.

## 2. Two upper bounds

**Two places per prime.** Start with the witnessing orders of a first failure. Mark two columns attaining the positive maximum at each active odd prime. At 2, if it is active, count the already marked columns attaining its maximum. For zero mark two, for an odd count mark one more, and for a positive even count add none. The marked columns now pass the local test. At least one is marked and at most $2r$ are marked. Minimality forces the whole family to be marked. Any varying finite family contains a first failure. The proof works for rational words by clearing denominators.

**One place per prime power for binary words.** When a first failure has size greater than two, every pair is invariant and every row contains both symbols. Any nonconstant binary row has an active order $p^e>1$ for some prime $p$. Otherwise all the prime-power cyclotomic polynomials for divisors of $N$ divide its integer row polynomial. They are distinct monic irreducibles and $\Phi_{p^e}(1)=p$. Evaluating their product at one would make the row weight divisible by $N$, impossible for a weight strictly between zero and $N$. No two rows can share such an order, since opposite active frequencies would witness variation in a pair. There are only $\Omega(N)$ available orders.

The second argument is a consequence of the stronger period divisibility theorem of [Zhang, Shum and Wong, Theorem 1](https://www.ie.cuhk.edu.hk/wp-content/uploads/fileadmin/staff_upload/wing/2009CommLett.pdf#page=3). They show that the product of reduced duty-factor denominators divides the common period for pairwise shift-invariant binary sequences. Their Example 1 already gives a binary triple with pairwise invariance and varying joint count. Theorem 3 treats a prime-power case with prescribed fractions and minimum period. Here the two-places argument applies to all integer words at arbitrary prime-power periods.

## 3. Paying once for a prime of exponent one

Call a prime *repeated* if its square divides $N$, and *simple* otherwise. For binary words the squarefree case is settled by Section 2. Assume $t\ge1$.

**Odd periods.** Mark two columns attaining the positive maximum at each repeated prime that is used. If no column is marked, start from any one column. Whenever a simple prime occurs in exactly one selected order, add another column carrying that prime. The full tuple supplies it. This costs at most one column per simple prime, because a repaired row stays repaired. All repeated primes retain a valid maximum, so the selected columns give a witness of size at most $2t+(r-t)$. For arbitrary integer words the same argument at odd squarefree periods costs at most $r+1$.

**Even periods.** The following counting argument handles the parity constraint. Think of one row per prime and one column per witnessing order.

1. For each repeated odd prime with positive maximum mark two top columns. If 2 is repeated and active, mark one of its top columns. If none is marked, mark any column. The number of marks is at most $2t-\mathbf1_{4\mid N}$. Keeping the marks ensures all repeated odd primes are valid. For 2 we only need the number of retained top columns to be even. At a simple 2, retaining zero is also allowed.
2. For every simple odd prime occurring in just two orders, connect the two columns by an edge. We will delete only whole connected components. If there are $a$ such edges, the number of columns is at most the number of components plus $a$.
3. Keep the marked components. Among the rest, call a component locked if deleting it alone would leave a singleton in some simple odd row of size at least three. Such a row locks at most one component, as that component contains all but one of its entries. A row used to lock a component cannot object to deleting any two unlocked components, since at least two entries in the locked component remain.
4. Call the other components free. Each contains an odd number of top entries at 2. Otherwise one could delete it and still have a nonempty witness. Deleting any two free components preserves parity, so some unused simple odd row must be reduced to a singleton. Each row can prevent at most three such pairs. Indeed both components must meet the row, since otherwise one would be locked. At most one entry lies outside the pair, so the row meets at most three components if it prevents any pair.

With $c$ free components this uses at least $\lceil c(c-1)/6\rceil$ additional rows. Since $c-\lceil c(c-1)/6\rceil\le2$, the number of columns is at most the number of marks plus the number of simple odd primes plus two. This is $r+t+1$ whether 2 is simple or repeated.

**Equality at the general bound.** For $r\ge2$, reaching $2r$ requires every prime to be repeated. In the first argument of Section 2 all primes must be active and no two top sets can overlap. Otherwise one could choose an overlapping column for two odd primes, or a column at the top for 2 while choosing for an odd prime, saving a mark. Each top set therefore has exactly two columns. If a prime is simple, deleting its pair keeps every other top set intact and erases that prime entirely. This gives a smaller nonempty witness.

## 4. Sharp examples from digits

For $r=1$ two copies of the indicator of a single slot work. For $r\ge2$ arrange the primes in a cycle $p_i$. Choose any set of vertices to split, using only repeated primes. Use the basic period
$$
N_0=\prod_i p_i\prod_{i\text{ split}} p_i.
$$
A uniform time gives independent digits $x_i$ modulo $p_i$, and a second digit $y_i$ at each split vertex. They are the low and high digits of time modulo $p_i^2$, with representatives starting at zero.

At a split vertex take two binary words, and at an unsplit vertex take one.

| Vertex | Tests for a one |
|---|---|
| Split | $A_i=[y_i=x_i]$ and $B_i=[x_{i+1}=y_i\bmod p_{i+1}]$ |
| Unsplit | $B_i=[x_{i+1}=x_i\bmod p_{i+1}]$ |

The means are $1/p_i$ for $A_i$ and $1/p_{i+1}$ for $B_i$. Each word has its own shift. A shift translates the low digits, and at a split vertex it translates the high digit with a carry depending on the original low digit.

**Every proper subfamily is invariant.** For fixed shifts, make a matrix with rows $x_i$ and columns $x_{i+1}$ at vertex $i$. Each entry counts the choices of the local high digit satisfying the included tests there, or is the indicator of the tests when there is no high digit. The trace of the cyclic matrix product counts the simultaneous hits. Every row sum of each matrix is constant. With a high digit there are $p_i$ choices for it unless $A_i$ fixes it. Given the local digits there are $p_{i+1}$ choices for the next low digit unless $B_i$ fixes it. Multiplying these row sums gives $N_0$ times the product of the included means.

Normalize each matrix by its row sum. They are now row stochastic. Omitting a $B_i$ makes rows identical there. Omitting $A_i$ while retaining $B_i$ also does so, since the shifted high digit runs through its alphabet once for each fixed low digit. A product of row-stochastic matrices with such a factor has identical rows. Its trace is one, proving the assertion.

**The full count has mean one and range $0,\ldots,m$** with $m=\min_i p_i$. With all tests, the matrices encode functions. Start at the smallest alphabet. The count is the number of fixed points after one turn, at most $m$. At zero shifts, each $0\le u<m$ passes unchanged all the way around. For a prescribed $0\le h\le m$, change only the $B_i$ immediately preceding the smallest prime. Write $p=p_i>m$.

* If this vertex is split, shift by $p-h\bmod p^2$ and zero modulo $m$. The shifted high digit becomes $u+[u\ge h]$. Thus exactly $u<h$ return to themselves.
* Otherwise shift by $p-h$. On the $p$ side the new value is $u+p-h$ for $u<h$ and $u-h$ otherwise. On the $m$ side the shift is $p-h$ as well. Thus the return value is $u$ or $u-p\bmod m$ respectively, and $m\nmid p$.

Averaging independent shifts gives the product of means times $N_0$, equal to one. Repeating the words up to $N$ multiplies all counts by $N/N_0$. Splitting every repeated prime gives $r+t$ words. Taking every prime squared gives $2r$, as claimed.

```sh
python3 -B scripts/words.py cycle 3 5 7 --split 3 7 --hits 2
```

## 5. The extra test at an even period

Take distinct odd primes $p,q$ and $N=2p q^6$. For time modulo $N$, use $x$ modulo 2, $y$ modulo $p$ and digits $z_1,\ldots,z_6$ in base $q$, starting at the units. Write $h(a)=[a=0]-[a=1]$ on either digit alphabet. Take these five binary words

$$
A=[z_3=0],\quad B=[x=[z_3\ne0]],\qquad
C_j=[z_{4+j}<1+(-1)^x h(y) u_j],\quad
(u_0,u_1,u_2)=(1,h(z_1),h(z_2)).
$$

A bracket denotes a zero or one. The nested condition in $B$ says that $x$ is zero exactly when $z_3$ is zero. The thresholds in the last three words are 0, 1 or 2. The means are $1/q,1/2,1/q,1/q,1/q$ in that order.

**Every proper subfamily is invariant.** Row $A$ has nonconstant order $q^3$, since summing over its third digit gives a constant. Row $B$ has nonconstant orders among $2,2q^3$, by its parity factor. For each $C_j$ average over digit $4+j$. What remains, after subtracting the mean, is proportional to $(-1)^x h(y)u_j$ with order $2p q^j$. The discarded frequencies have exact $q$-depth $4+j$. None can be used in a zero sum, as the highest such depth would be unique.

A surviving relation needs some $C_j$, since $A,B$ alone cannot cancel. It then needs at least two by the prime $p$. The highest $q$-depth among those $C_j$ occurs once and is positive. Consequently both $A$ and $B$ must occur with depth three. Parity now requires an odd number of $C_j$, hence all three.

**Exact count law.** The fivefold mean is $\mu=pq^2$. For independent uniform shifts the count takes precisely the five values $\mu-4,\mu-2,\mu,\mu+2,\mu+4$. For the two primes in the following table, each entry in a column with a pair of counts is the probability of *each* count.

| Period | $\mu$ | $\mu\pm4$ | $\mu\pm2$ | $\mu$ probability |
|---|---:|---:|---:|---:|
| 7,290 | 45 | $8/2025$ | $64/2025$ | $209/225$ |
| 93,750 | 75 | $16/9375$ | $256/9375$ | $8831/9375$ |

Here is the law for all $p,q$. With probability $1-12/(p^2q)$ return $\mu$. Otherwise choose $a=1/q^2$ with probability $(q-1)/q$ and $a=(q-1)/q^2$ with probability $1/q$. Given $a$, take two independent variables $E,E'$, each equal to $+1,-1,0$ with probabilities $a,a,1-2a$. Return
$$
\mu+2(E'-E).
$$
In particular the variance is $384(q-1)/(p^2 q^4)>0$. This finishes the proof of $H(2p q^6)=5$.

**Derivation.** Set the shift of $A$ to zero by translating time. It fixes $z_3=0$. Row $B$ fixes the parity, so $(-1)^x$ becomes a sign depending on $w=z_1+qz_2$. Count the choices of the three high digits in descending order. Each shifted high digit is translated by a quantity fixed by lower digits, so the number of choices is the corresponding threshold. The joint count is a sum of products of these three thresholds over $w,y$.

In the expansion, a single nonconstant term vanishes upon summing over $y$. Every term with exactly two nonconstant factors loses the parity sign and sums to zero over $w$. Indeed it contains at least one shifted digit contrast, and if it contains both, the second has zero sum over the high digit with the low digit fixed. The constant term gives $\mu$. In the remaining triple product the sum over $y$ is a sum of three multiplied translates of $h$. It is nonzero exactly when two of their shifts agree and the third is adjacent to them. In that case it is $\pm1$. The probability is $6/p^2$.

Write the shift of $B$ modulo $q^3$ as $s q^2+d$ with $0\le d<q^2$. Unless $s=0$ or $q-1$, the parity sign is constant and the triple product sums to zero. In the two remaining cases, up to an overall sign it is $2[w<k]-1$, where $k=q^2-d$ is uniform on $1,\ldots,q^2$. The contrasts from the two other digits have product
$$
h((w+a_1)\bmod q)\,H(w),\qquad H(w)=h(\lfloor(w+a_2)/q\rfloor\bmod q),
$$
with independent uniform shifts $a_1\bmod q,a_2\bmod q^2$. Their product sums to zero over the full cycle. The count deviation is therefore, up to sign, twice the prefix sum of this product through $k-1$.

Set $D(w)=[w+a_1\equiv1\bmod q]$, $d_0=D(-a_2)$, $E(w)=H(w)(D(w)-d_0)$. Then
$$
E(w+1)-E(w)=H(w)h((w+a_1)\bmod q).
$$
The possible changes in $H$ occur at $w+1\equiv-a_2\bmod q$, where the other factor vanishes. Thus the prefix sum equals $E(k)-E(0)$.

Condition on the relative low-digit shift $a_1-a_2\bmod q$. Then $a_2$ is still uniform and $a_2+k$ is an independent uniform point in the same cycle. The two endpoint values are independent. If $d_0=0$ the nonzero low-digit factor occurs once per $q$ slots, and if $d_0=1$ it occurs $q-1$ times. The high digit gives each sign once per $q$ possibilities. This is the stated mixture. Overall signs do not change the symmetric distribution, and the conditions at $p$ and $q$ are independent.

```sh
python3 -B scripts/words.py five 3 --other 5
python3 -B scripts/words.py five 5 --other 3
```

## 6. Computing a smallest witness

For a row of period $L$ and $d\mid L$, set $b_j=\sum_{x\equiv j\bmod d}w(x)$. The energy at exact order $d$ is

$$
E(d)=d\sum_{j=0}^{d-1}b_j^2-
        \sum_{\substack{e\mid d\\e<d}}E(e).
$$

Orthogonality gives the first term as the sum of squared Fourier magnitudes for orders dividing $d$. Keep orders $d>1$ with positive energy. Repeating the row changes the scale of nonzero coefficients and preserves their orders.

The [calculator](scripts/words.py) scans rows once after finding these supports. Keep a shortest path to each achievable order of the current partial sum. Start with the empty path at order one. A row may be skipped or contribute any active nontrivial order. For a sum of two frequencies of orders $d,e$, the new depth at each prime is the larger of the two depths when they differ. For equal positive depths it can be any depth up to that maximum at an odd prime, and any strictly smaller depth at 2. This follows by adding two units in the corresponding prime-power component. All combinations are possible by the Chinese remainder theorem. Since all representatives of a given order are equivalent by unit scaling, the path length and current order suffice. Save the shortest nonempty return to order one. Its rows form a smallest varying subfamily.

For words with zero mean, finding a varying subfamily need not imply that the sum for *all* rows varies. The calculator returns the subfamily. For nonempty binary patterns, averaging over the omitted rows proves the implication.

```sh
python3 -B scripts/words.py binary 1001 100000010110 100010001 101101101010010010
python3 -B scripts/check_words.py
```

The [independent checks](scripts/check_words.py) compare against direct translation on 39,490 small families, including signed rows, and enumerate 2,304 order transitions. They also test 40 digit cycles and 132 prescribed counts. A separate check uses cyclic autocorrelations $D_i(h)=\sum_x w_i(x)w_i(x+h)$. For $k$ rows of period $N$, expanding the second moment gives

$$
N^{2k-2}\operatorname{Var}(C)
=N^{k-1}\sum_{h\bmod N}\prod_i D_i(h)
-\left(\prod_i\sum_x w_i(x)\right)^2 .
$$

The checker uses packed integer multiplication for these autocorrelations and compares them to direct sums on 1,022 words. It verifies zero variance for every nonempty proper subfamily of both five-word examples, the positive variance of the full family and the count at a specific shift vector for each point of the distribution. It also enumerates all remaining shift choices after summing out the three highest digits, independently of the endpoint formula. See [the recorded report](checks/words.txt).

## 7. Scope of the proofs

| Argument | Lean sources |
|---|---|
| Fourier inversion and variation | [WordLinear](TwoPrimeWindows/WordLinear.lean), [WordWave](TwoPrimeWindows/WordWave.lean), [WordModes](TwoPrimeWindows/WordModes.lean) |
| Unit action and extraction | [WordGalois](TwoPrimeWindows/WordGalois.lean), [WordWitness](TwoPrimeWindows/WordWitness.lean) |
| Local and global relations | [WordRelation](TwoPrimeWindows/WordRelation.lean), [WordLocal](TwoPrimeWindows/WordLocal.lean), [WordChoose](TwoPrimeWindows/WordChoose.lean) |
| Two places per prime | [WordCompress](TwoPrimeWindows/WordCompress.lean), [WordBound](TwoPrimeWindows/WordBound.lean), `Words.small` and `Words.test` |
| Odd period bound | [WordExtend](TwoPrimeWindows/WordExtend.lean), [WordOdd](TwoPrimeWindows/WordOdd.lean), [WordOddBound](TwoPrimeWindows/WordOddBound.lean) |
| Cyclotomic argument and fixed binary periods | [WordLayers](TwoPrimeWindows/WordLayers.lean), [WordCapacity](TwoPrimeWindows/WordCapacity.lean), [WordBinary](TwoPrimeWindows/WordBinary.lean), `Words.First.omega` and `Words.First.refined` |

Lean proves the integer upper bounds, the prime-power capacity argument and the binary upper bound at odd and cube-free periods. The component count for other even periods, the examples giving sharpness, the distribution and the calculator have written proofs here. The numerical checks do not replace those proofs. No priority claim is made.
