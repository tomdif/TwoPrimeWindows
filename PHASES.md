# How many windows can hide a dependence?

[Cycle criterion in Lean](TwoPrimeWindows/WindowGraph.lean) · [Inverse theorem](TwoPrimeWindows/WindowInverse.lean) · [Exact counts](TwoPrimeWindows/WindowCounts.lean) · [Calculator](scripts/phases.py)

This chapter treats consecutive blocks. [Arbitrary periodic words](WORDS.md) have a different sharp bound and a test using orders of frequencies.

Four periodically repeating blocks can have the following behavior.

* Every single, pair and triple has exactly the same intersection count after **arbitrary independent shifts**.
* The average fourfold count is one.
* Sliding just one block gives **every integer from 0 to 101** as the fourfold count. No shifts can produce a larger count.

Here are the periods and lengths.

| Window | Period | Length | Fraction of the period |
|---|---:|---:|---:|
| 0 | 11,009 | 109 | $1/101$ |
| 1 | 10,403 | 101 | $1/103$ |
| 2 | 11,021 | 103 | $1/107$ |
| 3 | 11,663 | 107 | $1/109$ |

The common period is 121,330,189. With all blocks starting at zero except window 0 starting at $h$, the surviving times are precisely $h,h+1,\ldots,100$ for $0\le h\le101$. For example, the following calculation gives 93.

```sh
python3 -B scripts/phases.py count 1/101 1/103 1/107 1/109 --starts 8 0 0 0
```

This note proves a criterion for fixed periods, solves the inverse problem of choosing periods for prescribed fractions, and determines the exact range of counts in a family that realizes the inverse theorem.

## 1. The cycle test

Choose positive integer periods $q_i$ dividing a common period $P$, and integer lengths $0<d_i<q_i$. Window $i$ consists of $d_i$ consecutive residues modulo $q_i$. Repeated windows are allowed. For phases $a_i$, define
$$
 C_S(a)=\#\{0\le t<P:\ 0<(t+a_i)\bmod q_i\le d_i\text{ for every }i\in S\}.
$$
Thus phase 1 starts a block at zero. An initial residue $h$ corresponds to phase $1-h$ modulo $q_i$. The calculator accepts **initial residues** for `count`.

Call $S$ invariant if $C_S$ is constant. Averaging over independent phases gives the only possible constant, $P\prod_{i\in S}d_i/q_i$. This is a finite question about the distribution of remainders of one integer sampled uniformly over a period. In the [integer recognition problem](PAIRED.md) a schedule has a different task, distinguishing profiles from their infinitely many readings.

**Theorem 1.** Draw the following directed edges between distinct vertices.
$$
             i\longrightarrow j
        \quad\Longleftrightarrow\quad
        \gcd(q_i,q_j)\nmid d_i.
$$
The following conditions are equivalent.

1. $S$ is invariant.
2. All counts on $a\in\{0,1\}^S$ are equal.
3. The directed graph on $S$ has no directed cycle.
4. For every subfamily and every translation, the count equals its average.

In particular, the shortest directed cycle has length equal to the smallest size of a noninvariant subfamily. If there are $k$ windows, computing the graph takes $O(k^2)$ gcd and divisibility tests. One can then check acyclicity in linear time in the graph size or find a shortest cycle by breadth-first search from every vertex. Neither operation enumerates the common period.

```sh
python3 -B scripts/phases.py graph 6:3 15:5 10:2
```

This gives the directed triangle $0\to2\to1\to0$. The example is due to [Zhang, Shum and Wong, Example 1 (2009)](https://www.ie.cuhk.edu.hk/wp-content/uploads/fileadmin/staff_upload/wing/2009CommLett.pdf), with a later treatment by [Huczynska and Hume, Example 7.8 (2025)](https://link.springer.com/article/10.1007/s10623-025-01566-3). The question here concerns all periodic words made of a single consecutive block in their specified period.

### Proof by moving endpoints

A sink $i$ has $\gcd(q_i,q_j)\mid d_i$ for all other $j$. If $L$ is the lcm of the other periods, then also $\gcd(q_i,L)\mid d_i$, by taking prime valuations. The Chinese remainder theorem gives an integer $x$ with
$$
             x\equiv 0\pmod L,\qquad x\equiv d_i\pmod {q_i}.
$$
Advancing $a_i$ by one adds the residue $t+a_i=0\bmod q_i$ and removes the residue $t+a_i=d_i\bmod q_i$. Translation by $x$ pairs the two endpoints while preserving all other windows. The count is therefore independent of $a_i$. Averaging this coordinate multiplies the count for the remaining windows by $d_i/q_i$. Every nonempty induced subgraph of an acyclic graph has a sink, proving the product rule on every subfamily.

In the other direction, take a shortest directed cycle $T$. Set all phases outside $T$ to 1, so these windows contain time zero. In every coordinate in $T$ take the value at phase 1 minus the value at phase 0. The mixed difference of $C_S$ equals
$$
 \sum_{0\le t<P} \mathbf 1_{\text{all other windows contain }t}
   \prod_{i\in T}
       \left(\mathbf 1_{t\equiv0\bmod q_i}-\mathbf 1_{t\equiv d_i\bmod q_i}\right).
$$
The summand at zero is one. On an edge $i\to j$, endpoint $d_i$ cannot occur together with endpoint zero at $j$. If $j\not\to i$, it cannot occur with $d_j$ either, since the common gcd divides $d_j$.

* For a cycle of length at least three, no reverse edge occurs. Only all-zero endpoints contribute.
* For a two-cycle the two opposite endpoints can also occur together. Their signs multiply to $+1$.

The mixed difference is positive in either case. Constant counts on the two-phase cube would give zero. This proves the theorem. The argument also shows why adding windows cannot hide a preexisting dependence when the new phases can be chosen freely.

Inspecting only the all-aligned count can fail. Windows $(q,d)=(2,1),(3,2),(6,3)$ all beginning at zero have one common time, equal to their mean. The graph has a two-cycle between the first and last windows.

## 2. How many coordinates must be checked?

Write $d_i/q_i=r_i/s_i$ in lowest terms, and let $R$ count the different primes dividing at least one $s_i$. The edge rule can also be written
$$
                   i\to j\quad\Longleftrightarrow\quad
                   s_i\nmid q_i/\gcd(q_i,q_j),\qquad i\ne j.
$$

**Theorem 2.** It suffices to test all subfamilies of size at most $\max(2,R)$. The bound is sharp as a function of $R$. If the denominators all share a prime, **testing pairs suffices**, regardless of the number of primes in their periods.

To prove the pair assertion, assume no two-cycle. Fix a prime $p$ dividing all $s_i$. On each edge $i\to j$, the missing reverse edge gives
$$
                 v_p(q_i)\le v_p(d_j)<v_p(q_j).
$$
Indeed $v_p(q_j)>v_p(d_j)$, and the smaller of the two period valuations must be at most $v_p(d_j)$. The valuations strictly increase along directed edges.

For the general assertion take a shortest cycle of length at least three. Each vertex $i$ has exactly one successor $f(i)$ within this set, since any extra edge would shorten the cycle. For each edge choose a prime $p_i$ with
$$
               v_{p_i}(d_i)<\min(v_{p_i}(q_i),v_{p_i}(q_{f(i)})).
$$
This prime divides $s_i$. Every other period in the cycle has valuation at most $v_{p_i}(d_i)$, since otherwise there is a second outgoing edge. Thus the two largest valuations identify the unordered pair of endpoints uniquely. No two edges of this cycle can have the same witness prime. This proves the bound.

For sharpness take $m\ge3$ distinct primes $p_i$, with indices cyclically ordered. Set
$$
                     q_i=p_{i-1}p_i,\qquad d_i=p_{i-1}.
$$
Only $i\to i+1$ occurs. Every proper subfamily is invariant. A repeated nontrivial window gives the two-vertex obstruction. The opening example uses this construction.

**Period constraint.** For a pairwise invariant family one has $\prod_i s_i\mid P$. This is [Zhang, Shum and Wong, Theorem 1](https://www.ie.cuhk.edu.hk/wp-content/uploads/fileadmin/staff_upload/wing/2009CommLett.pdf#page=3) for arbitrary binary words. Our [Lean proof for blocks](TwoPrimeWindows/WindowPrime.lean) uses the disjoint integer intervals
$$
                      (v_p(d_i),v_p(q_i)]\ \subseteq\ [1,v_p(P)]
$$
for each fixed prime $p$, with an empty interval when the right endpoint is smaller. An overlap would give a two-cycle. Each interval contains $v_p(s_i)$ levels. The common-prime assertion above assumes consecutive blocks and allows any common period. Theorem 3 in the same 2009 paper treats general binary words with prime denominator $p$ at minimum period $p^k$ for $k$ words.

## 3. The inverse problem

Suppose only the proper fractions $r_i/s_i$ are given, each in lowest terms. We can realize one fraction with any period $q_i$ divisible by $s_i$ by setting $d_i=q_i r_i/s_i$. Call the family a **first failure** when every proper subfamily is invariant but the entire family is not. Can the periods be chosen to make the given list a first failure?

**Theorem 3.** For $k\ge3$ a first failure is possible at a prescribed positive common period $P$ exactly when $\prod_i s_i\mid P$ and there is a cyclic ordering with these properties.

1. Each prime occurs in just one denominator or in two successive denominators.
2. Each denominator has a prime absent from its predecessor.

The numerators can be chosen freely subject to the given reduced denominators. The smallest possible common period, whenever the conditions hold, is $\prod_i s_i$. For two fractions just take both periods equal to any common multiple of the two denominators.

### Necessity

By Theorem 1 a first failure forms a directed cycle through all vertices with no additional edges. Pairwise invariance gives the period constraint. A prime $p$ dividing two reduced denominators forces at least one edge between them, directed from a vertex of smaller period valuation toward a larger one. Equal valuations would give a two-cycle. If three denominators contained $p$, the one with smallest valuation would have two outgoing edges. This proves condition 1.

The prime $p_i$ witnessing $i\to i+1$ in Theorem 2 cannot divide $s_{i-1}$. Otherwise $v_{p_i}(q_{i-1})\le v_{p_i}(d_i)<v_{p_i}(q_{i+1})$ and the predecessor would also have an edge to $i+1$. This proves condition 2.

### Construction

For the chosen order let $b_i$ be the largest divisor of $s_i$ coprime to $s_{i-1}$. Repeatedly divide out the gcd with $s_{i-1}$ until that gcd is one. The $b_i$ are pairwise coprime and greater than one. Use
$$
                  q_i=s_i b_{i-1},\qquad d_i=r_i b_{i-1}.
$$
All these periods divide $\prod_i s_i$. Every prime of $s_i$ occurs in $b_i$ or $b_{i-1}$. A prime of $b_i$ occurs in just $q_i,q_{i+1}$, and its exponent in $q_i$ is exactly its exponent in $b_i$. Hence the gcd of successive periods is $b_i$, and nonadjacent periods are coprime. The gcd $b_i$ divides $d_{i+1}$ and is coprime to $d_i$, giving exactly the intended cycle.

For instance the denominators $6,10,15$ intersect in pairs but have no common prime. They give $b=(2,5,3)$ in this order. For unit numerators this yields periods $18,20,75$, lengths $3,2,5$ and common period $900$.

```sh
python3 -B scripts/phases.py widths 1/6 1/10 1/15
```

### Finding an order without enumerating permutations

Join indices whose denominators have gcd greater than one. Check that no vertex has degree greater than two and that no prime belongs to three denominators. After the degree check the latter only requires a three-way gcd at each vertex of degree two. The connected components are paths, isolated vertices or cycles.

* If a cycle is present, it has to contain every vertex. Its order works.
* In a path with at least two vertices, at least one end needs a private prime, meaning a prime absent from all the other denominators. Orient the path so it finishes at such an end. Test this by checking that the largest divisor of that end coprime to its neighbor is greater than one.
* Isolated vertices have private primes. Concatenate the oriented paths and isolated vertices in any order and close the circle.

These tests are necessary because every edge of the undirected graph must be a pair of neighbors in the cyclic order. They are sufficient because an interior vertex shares a prime with its successor absent from its predecessor, and a path end has the required private prime. The algorithm uses polynomially many operations on the binary inputs.

## 4. Exactly how far can the count move?

**Theorem 4.** Use the construction of Theorem 3 with all $r_i=1$. At the least period the mean is one. The possible counts are exactly
$$
                          0,1,\ldots,m,\qquad m=\min_i b_i.
$$
If $b_i=m$, put the initial residue of window $i$ at $h$, $0\le h\le m$, leaving the others at zero. The set of surviving times is precisely $[h,m)\cap\mathbb Z$.

**Upper bound.** The length of window $j$ is $b_{j-1}$ and divides $q_j$. Any translate of that block contains exactly one lift of each residue modulo $b_{j-1}$. A surviving time modulo $b_i$ therefore determines its residue modulo $q_{i+1}$, hence modulo $b_{i+1}$. Continuing around the cycle determines the time modulo all the periods. The lcm is $\prod_j s_j$ by Theorems 2 and 3, so the time in the least period is unique. There are only $m$ initial residues.

**Attainment.** Let $t$ survive, and put $u=t\bmod m$. In all the unshifted windows the forced lift is $u$ itself since $u$ is smaller than every length. At $i$ the lift in $[h,h+b_{i-1})$ is either $u$ or $u+b_{i-1}$. The latter is impossible modulo $m$, since $m>1$ is coprime to $b_{i-1}$. Thus $t=u\ge h$. Conversely every integer in $[h,m)$ survives.

The [Lean range proof](TwoPrimeWindows/WindowRange.lean) works whenever the current and next lengths divide each period and the minimum length does not divide the preceding length, with the count taken in a least period. The [specialization](TwoPrimeWindows/WindowCounts.lean) checks these hypotheses for the constructed family.

### Counting for other numerators

For the order in Theorem 3 define a matrix $M_i$ with $b_{i-1}$ rows and $b_i$ columns. Entry $(x,y)$ counts the residues in the translated window that reduce to $x$ modulo $b_{i-1}$ and $y$ modulo $b_i$. The count in a least period equals
$$
                             \operatorname{tr}(M_0 M_1\cdots M_{k-1}).
$$
Indeed matching each adjacent pair modulo its gcd is exactly the compatibility required by the Chinese remainder theorem. Each compatible tuple determines one time. Each row of $M_i$ sums to $r_i$, so the trace is at most $m\prod_i r_i$ by starting at the smallest matrix dimension. The [calculator](scripts/phases.py) propagates sparse rows, counting repeated lifts with multiplicity. Its work can grow with the lengths of the blocks. Computing the graph alone avoids this cost.

## 5. How hard is it to find the largest first failure?

For a list of at least two reduced widths let $H$ be the largest size of a sublist on which a first failure is possible. Equivalently, it is the largest possible size of the *smallest* noninvariant subfamily, over choices of periods for which some dependence exists. To see the equivalence, extend any first failure to the remaining widths one at a time. Given current common period $L$, use $q=Ls$ and $d=Lr$ for the new width $r/s$. The new vertex is a sink at insertion, so no new directed cycle arises.

**Theorem 5.** Given the widths and a threshold $k$, deciding whether $H\ge k$ is NP-complete. This holds even for unit numerators, squarefree denominators and primes appearing in at most two denominators.

**Proof.** A subset and cyclic order certify a positive answer by Theorem 3, with the two-vertex case immediate. For hardness take an instance $G$ of [Independent Set](https://www.cs.cmu.edu/~15451-s20/lectures/lec16-np-beamer.pdf#page=17) with at least one vertex. Replace each vertex by four mutually nonadjacent copies. Between the classes of each original edge put all sixteen edges. Assign a different prime to every new vertex and every new edge. For each copied vertex take its denominator to be its own prime times the primes of the incident edges. Its numerator is one. These products have polynomial bit size. The required primes can be generated in polynomial time by a sieve, since the $n$-th prime is $O(n\log(2n))$ by the [prime number theorem](https://dlmf.nist.gov/27.12).

The overlap graph is exactly this graph of copies. If $\alpha(G)$ denotes the independence number, then
$$
                               H=4\alpha(G).
$$
All copies of an independent set give isolated vertices, each with a private prime, hence a feasible order. Conversely the graph induced by any feasible sublist has degree at most two. Pick a represented original vertex and delete all its selected copies and all the selected copies of its neighbors. If no neighbor is represented, this removes at most four copies. Otherwise each class at either end of a represented edge has at most two selected copies, and any one copy of the chosen vertex sees at most two selected neighbors in total. Again at most four copies are removed. Iteration gives an independent set of original vertices of size at least a quarter of the sublist. This proves the equality and gives the threshold reduction $k\mapsto4k$.

The `largest` command searches subsets in decreasing size and applies the polynomial test from Section 3 to each. It is intended for small inputs.

```sh
python3 -B scripts/phases.py largest 1/4 1/6 1/10 1/15 1/7
```

## 6. Scope of verification

| Argument | Lean declarations and sources |
|---|---|
| Counts, endpoint identity and averaging | [WindowPeriod](TwoPrimeWindows/WindowPeriod.lean), [WindowProduct](TwoPrimeWindows/WindowProduct.lean) |
| Mixed differences and equivalences | [WindowDifference](TwoPrimeWindows/WindowDifference.lean), [WindowGraph](TwoPrimeWindows/WindowGraph.lean), `binary_iff_flat` and `flat_iff_acyclic` |
| Common prime, period divisibility, small witnesses | [WindowPrime](TwoPrimeWindows/WindowPrime.lean), [WindowMinimal](TwoPrimeWindows/WindowMinimal.lean), `pair_test` and `small_test` |
| Cycle structure and necessary prime assignments | [WindowTour](TwoPrimeWindows/WindowTour.lean), [WindowPattern](TwoPrimeWindows/WindowPattern.lean) |
| Construction and inverse theorem | [WindowLinks](TwoPrimeWindows/WindowLinks.lean), [WindowCycle](TwoPrimeWindows/WindowCycle.lean), [WindowInverse](TwoPrimeWindows/WindowInverse.lean), `classify` |
| Upper bound, sliding and exact range | [WindowInject](TwoPrimeWindows/WindowInject.lean), [WindowSlide](TwoPrimeWindows/WindowSlide.lean), [WindowRange](TwoPrimeWindows/WindowRange.lean), [WindowCounts](TwoPrimeWindows/WindowCounts.lean), `Pattern.spectrum` |

Lean states acyclicity as the existence of a sink in every nonempty induced subgraph. The inverse theorem uses the equivalent formulation with each prime assigned to its first position after an absence. The family of examples giving sharpness for every number of primes, the polynomial algorithm, the matrix calculation and the complexity reduction have written proofs.

The [independent checker](scripts/check_phases.py) compares the cycle test with direct phase counts for 82,215 families. It checks 4,290 width lists by enumerating orders, 138 of them also by enumerating possible periods, 880 matrix counts against direct enumeration, all 102 values in the opening example and the reduction for all eight labelled graphs on three vertices. See the [recorded report](checks/phases.txt) and [Lean audit](checks/lean.txt). These results concern consecutive blocks in the specified periods. No priority claim is made.
