# When integer approximation controls return times

[Main paper](output/pdf/Two_Prime_Windows.pdf) · [All 19 calculations](checks/gap_structure.txt) · [A cubic example](#an-explicit-cubic-example)

How long can we go between successful windows? A good integer approximation can explain a long interval with no success. The converse can require **several** approximations in succession. The maximum number needed is a finite graph invariant.

For example, suppose the integer approximation exponent below is $2$. For thirds at $p=3$ the largest limiting ratio between successive successes is exactly $2$. For four cells at $p=11$ it can reach $2^3=8$, even though both windows have the least side that forces recurrence.

## Two numbers attached to a profile

Fix an integer $B\ge2$. An element $x\in\mathbb Z_B=\varprojlim\mathbb Z/B^n\mathbb Z$ has least residues $r_n$ and phases $y_n=r_n/B^n$. Thus
$$
      r_{n+1}=r_n+d_nB^n,\qquad
      y_{n+1}=(y_n+d_n)/B,\qquad 0\le d_n<B.
$$
Here the digits are integers, written in order of **increasing** place value. Ordinary integers can be signed. A common rational is one rational, with denominator coprime to $B$, in every local component.

For a noninteger $\beta$ define
$$
  \nu_B(\beta-z)=\max\{m:\beta\equiv z\bmod B^m\},\qquad
  \mu_B(\beta)=\limsup_{\substack{z\in\mathbb Z\\|z|\to\infty}}
        \frac{\nu_B(\beta-z)}{\log_B|z|}.
$$
The exponent measures how many digits of precision one can get per digit of an ordinary integer. The restriction $|z|\to\infty$ discards the finitely many small denominators of the displayed ratio.

Fix a partition of the circle into open cells $J_i=(i/S,(i+1)/S)$ with $B\mid S$, and mark some cells bad. A row succeeds when its phase is in a good cell. An unmarked boundary convention is immaterial for nonzero $x$. Infinitely many grid endpoints would give $B^n\mid Sx$ for arbitrarily large $n$, hence $Sx=0$ and $x=0$ by torsion-freeness.

Write $n_1<n_2<\cdots$ for successive successes at positive rows. Put
$$
                 G(x)=\limsup_{i\to\infty}\frac{n_{i+1}}{n_i}.
$$
These ratios concern the row indices. A ratio of 2 means a wait comparable with all the rows already seen.

For a two-prime square take $B=2p$, $S=rB^w$ and call a cell bad if the phases $2^a p^b y$, $0\le a,b\le w$, miss at least one of the $r$ equal open arcs. The condition is constant on each $J_i$. Each square has side $w+1$, ending at $(n,n)$.

## The three finite inputs

Use chronological edges, which reverse the orientation in the main paper. From $i$ the digit $d$ sends every point in $J_i$ into
$$
                        j=\left\lfloor\frac{i+dS}{B}\right\rfloor .
$$
The $B$ possible successors are distinct. Keep only the bad vertices and edges between them.

Assume there is at least one good cell, at least one bad cycle, and every cyclic strongly connected component of the bad graph is a simple cycle. The last condition is exactly the test for recurrence in Theorem F of the paper. All three assumptions hold at the 19 sharp sides below.

1. Let $k$ be the maximum number of distinct cyclic components met by one directed walk in the bad graph. Contracting the components gives an acyclic graph on which a longest weighted path computes $k$.
2. Each cycle gives a periodic orbit of **points in the closed cells** by iterating its inverse branches $y\mapsto(y+d)/B$. The composition over a circuit is a contraction with a unique fixed point. For a period $t$ its denominator divides $B^t-1$, and the denominator stays the same around the orbit. Let $M$ be the least common multiple of the reduced denominators, so $\gcd(M,B)=1$. This multiplier is defined by the cycles. It can differ from the sufficient multiplier used in Theorem H of the paper.
3. For each $a=0,\ldots,M-1$, test the two sides of $a/M$ on the circle. A side means the cell containing all sufficiently close points on that side. At zero the left side wraps around. Call the condition that **all** these sides are bad $U$.

## Theorem 1. Exact range of the two exponents

Suppose $Mx$ is not an ordinary integer. Then there are infinitely many successes. Write $u=\mu_B(Mx)$ and $g=G(x)$. In the extended interval $[1,\infty]$ the entire range is
$$
 \boxed{\begin{array}{ll}
             u\le g\le u^k & \text{if }U\text{ holds},\\
             1\le g\le u^k & \text{otherwise}.
          \end{array}}
$$
Every pair in the indicated range occurs for continuum many profiles with no common rational. More precisely, in the metric with cylinders of length $n$ of diameter $B^{-n}$, the set realizing each pair has
$$
         \dim_H=\frac1{\max\{u,g\}},\qquad \dim_P=1 ,
$$
with $1/\infty=0$. Here $\dim_H$ and $\dim_P$ denote Hausdorff and packing dimensions.

The table gives all 19 cases compactly. The entries in each side list correspond in order to the resolutions in the second column.

| $p$ | $r$ | Sharp side | $k$ | $M$ | $U$ |
|---:|:---|:---|---:|---:|:---:|
| 3 | 2, 3, 4 | 2, 3, 5 | 1 | 1 | yes |
| 3 | 5, 6 | 9, 9 | 2 | 115 | no |
| 3 | 7, 8 | 11, 11 | 3 | 805 | no |
| 5 | 2 | 3 | 1 | 1 | yes |
| 5 | 3, 4, 5 | 6, 6, 6 | 1 | 3 | yes |
| 7 | 2 | 3 | 1 | 1 | yes |
| 7 | 3, 4 | 8, 8 | 1 | 3 | yes |
| 11 | 2 | 3 | 1 | 1 | yes |
| 11 | 3 | 5 | 2 | 21 | no |
| 11 | 4 | 5 | 3 | 21 | no |
| 13 | 2 | 3 | 1 | 1 | yes |
| 13 | 3 | 12 | 1 | 17187 | no |

The [structure checker](scripts/check_gap_structure.py) computes $k$, the periodic points, $M$ and the two sides by integer and rational arithmetic. In every negative entry the left side of $1/M$ is already a good cell. The [threshold checker](scripts/check_general_windows.py) separately checks the sharp sides.


## Proof of the bounds

### 1. Changes of the centered integer

Take $z_n$ to be the representative of $\beta=Mx$ in $[-B^n/2,B^n/2)$. List the positive rows $t_i$ where $z_{t_i}\ne z_{t_i-1}$. There are infinitely many such rows since a constant tail represents one integer. The representatives never return after a change. Indeed a value occurring twice would remain in every intermediate centered interval and represent the required residue.

For $t=t_i$, $t'=t_{i+1}$, congruence and the size of the preceding representative give
$$
          B^{t-1}/2\le |z_t|\le B^t/2,\qquad
          \nu_B(\beta-z_t)=t'-1.
$$
Conversely, if an arbitrary large $z$ agrees through $m$ and $2|z|<B^m$, then $z=z_m$. When $2|z|\ge B^m$, the ratio of precision to logarithmic size is at most $1+o(1)$. This proves
$$
                   \mu_B(\beta)=\limsup_i t_{i+1}/t_i.                 \tag{1}
$$

### 2. What a cycle forces

During a stretch starting at row $s$ inside one simple cyclic component, let $\xi_s$ be its periodic point and follow its orbit in the closed cells. The digits agree, so for each row $j$ of this stretch
$$
         y_j-\xi_j=B^{s-j}(y_s-\xi_s),\qquad M\xi_j\in\mathbb Z .
$$
This includes the two possible lifts $0,1$ of the origin. Choose $d_1$ with $B^{d_1}>2M$. From row $s+d_1$ to the end of this stretch,
$$
                        z_j=MB^s(y_s-\xi_s).
$$
The displayed integer is both constant and strictly centered.

A failed run passes through each component at most once. It has at most $k$ cyclic stretches. The total number of rows outside their constant parts is at most
$$
                 C=|V|+kd_1 ,
$$
where $V$ is the bad vertex set. This also rules out an infinite failed tail, since such a tail eventually repeats one cycle and would make $Mx$ integral.

For successive hits $a<b$, partition the rows $a+1,\ldots,b-1$ into the constant parts and the remaining single rows. Telescope $b/a$ by multiplying $(j+1)/j$ for $a\le j<b$. The factors over one constant part multiply to at most the ratio of the two changes enclosing it, by (1). The remaining product is at most $(1+1/a)^{C+1}$. Taking a limsup proves $g\le u^k$, including $u=1$. The bound is automatic for $u=\infty$.

### 3. What a constant integer forces

On a stretch with $z_j=z$, define $a_j$ modulo $M$ by
$$
       M r_j=z+B^j a_j,\qquad
       a_{j+1}\equiv B^{-1} a_j\pmod M .
$$
Here one first defines the integer quotient in the equality and then reduces it for the recurrence. On the circle, $y_j=a_j/M+z/(MB^j)$. For sufficiently late stretches $z\ne0$.

If this stretch begins at $s$, choose $d_0$ with $B^{d_0}>S$. From $s+d_0$ onwards the perturbation has size less than $1/(SM)$, the minimum possible nonzero distance between an $M$-grid point and an $S$-grid point. Hence the cell sequence is determined by $a_j\bmod M$ and the sign of $z$. It is periodic for as long as the integer stays fixed, with period dividing $T=\operatorname{ord}_M(B)$, taking $T=1$ if $M=1$.

If $U$ holds, every such row fails. The interval $[t_i+d_0,t_{i+1}-1]$ thus contains no hits whenever it is nonempty. Equation (1) gives $g\ge u$ by bounding the enclosing gap between successes, with the case $u=1$ immediate.

We also get a useful fact without $U$. In a constant stretch that lies inside one failed run, if at least $T+1$ rows remain after the first $d_0$, the remaining cells are all in **one** cyclic component. They follow a periodic walk, and one full period with its return edge has been seen.

## Proof of sharpness

The choices of digits below always produce genuine residues. Given any preceding phase, the $B^l$ continuations at distance $l$ are $(j+y)/B^l$, $0\le j<B^l$. Thus a fixed number of digits steers every starting phase into a prescribed open interval. We can insist on both a good row and a change of centered integer in a bounded number of steps by steering first into a good cell and then into $\|My\|>1/(2B)$. Here $\|\cdot\|$ denotes distance to the nearest integer. The latter forces a change since an unchanged representative has distance at most $1/(2B)$.

### A long failure with several approximations

For a fixed factor $v>1$, choose a path through $k$ cyclic components. Keep the finite connecting paths fixed. At a large prescribed row $s$, enter the first component. Traverse its cycle as often as needed before taking the next connector, and repeat this rule in every component. End the $j$-th cyclic stretch at
$$
                        v^{j/k}s+O(1),\qquad 1\le j\le k .
$$
These times can be adjusted within one circuit to use the correct exit vertices. The entire walk fails. Force a good row and a change on each side of the walk, within bounded distance.

Changes are confined to a bounded neighborhood of the entry, the transitions and the exit by step 2. There is at least one change near each internal transition as well. Otherwise take the rows from $d_0+T+2$ places before leaving the first cycle to $T+2$ places after arriving at the next one. For sufficiently large $s$ these rows lie within the two long stretches and the connector. If the integer were constant there, the last observation of step 3 would put vertices on both cycles in a single component, a contradiction.

Consequently this block has a hit gap of ratio $v+o(1)$, and the largest change gap has ratio $v^{1/k}+o(1)$. The same construction on a single cycle gives both ratios $v+o(1)$. All errors in boundary locations are bounded independently of the prescribed lengths.

### An approximation that keeps succeeding

When $U$ is false, select a good side of a rational point $a/M$. The inverse of multiplication by $B$ on the $M$-grid gives a periodic orbit through it. Choose the same side at every step. At zero use the lift $0$ on its right and $1$ on its left. With these lifts the branch digits are integers from $0$ to $B-1$.

Steer the phase to the chosen side within $1/(2SM)$ of its center and follow the orbit digits until $vs+O(1)$. The difference from the center shrinks by $B$ each step. Thus $z_j$ is constant throughout, yet the good cell returns at least once per period. With good rows and changes forced just before and after the block, the change ratio tends to $v$ and the hit gaps inside the block stay bounded.

### Assembling an arbitrary allowed pair

Use arbitrarily late blocks with starting rows $s_i$ so far apart that $s_{i+1}\ge(e_i+2)^2$, where $e_i$ is the preceding block end. Alternate the following two choices, omitting factors equal to one.

* Use a walk through $k$ components with factor $g$. It costs a change ratio $g^{1/k}\le u$.
* Force change ratio $u$. If $U$ holds use a single cycle, which costs a hit ratio $u\le g$. Otherwise use the good side construction.

Replace an infinite factor by finite ones tending to infinity. All rounding errors at that limit are bounded in row indices. In the free intervals use bounded groups of digits at square-numbered rows to force both a hit and a change. Skip any group that would overlap the bounded controls at a block boundary, and start sufficiently late to keep the groups disjoint. Distances there are $O(\sqrt n+1)$ at row $n$, so those intervals contribute no additional relative gaps. If there are no long blocks, use the square-numbered controls alone.

The remaining digits are completely free. This proves attainment and gives continuum many examples after removing the countably many common rationals.

## Dimension proof

For $1<u'<u$, the approximations counted by $\mu_B(Mx)$ give infinitely many covers of the following form. For a given $n$, choose $|z|\le B^n$ and require $Mx\equiv z\bmod B^{\lfloor u'n\rfloor}$. Use a slightly larger intermediate slope than $u'$ to absorb rounding of $n=\lceil\log_B|z|\rceil$. As $M$ is a unit, these are $O(B^n)$ cylinders of length $\lfloor u'n\rfloor$. Summing powers of diameters gives an upper bound $1/u'$. Let $u'$ increase to $u$.

For $1<g'<g$, infinitely many starts $n$ have a failed run from $n+1$ through $\lfloor g'n\rfloor$. There are at most $B^n$ possible prefixes and only polynomially many bad continuations of this length. Indeed a walk is specified by a bounded list of components, entry and exit vertices, and time spent on each simple cycle. From one vertex each edge specifies the digit. The same covering argument gives the other upper bound $1/g$. Either exponent equal to one just gives the ambient bound.

For the reverse inequality, put independent uniform digits at every free position in the construction. Use deterministic choices for the steering digits, with a fixed number of positions per control. Take all block lengths and paths fixed in advance. A length-$n$ cylinder carrying mass has probability $B^{-f(n)}$, where $f(n)$ counts free positions in the prefix. The square-numbered controls cost $O(\sqrt n)$ positions and the earlier blocks have total length $o(s_i)$. Thus
$$
            \liminf_n f(n)/n=1/\max(u,g),\qquad
            \limsup_n f(n)/n=1.
$$
The minima occur asymptotically at block ends and the maxima at their beginnings. If both factors are one the two limits are one.

The first limit gives the Hausdorff lower bound by the cylinder mass estimate. For the second, in any countable cover of a full-measure set one piece has positive outer measure. At the beginnings of blocks that piece needs at least a positive constant times $B^{f(n)}$ cylinders of length $n$. Its upper box dimension is one. The countable-cover definition of packing dimension gives the claim. For the controls-only case take all large $n$. The measure has no atoms, so removing every common rational preserves these bounds.


## An explicit cubic example

Take $B=22$, $p=11$, $r=4$, side $5$, $S=4\cdot22^4=937024$, $M=21$. Start at $s=7$ with $r_7=15973$, so the phase is in cell 6. At each stage append the following base-22 digits, lowest place first. Bracketed powers mean repetitions.

$$
   [0]^s,\quad 2,\quad [3]^{2s-1},\quad [7]^{4s},\quad 0,\quad
                        0,11,1,0,0,0 .
$$
Replace $s$ by $8s+7$ and repeat. The last six digits represent $726=6B^6/S$, so the new cell is exactly 6 regardless of the preceding phase.

| Digit operation | Cells reached in order |
|---|---|
| First zero and its repetitions | 0, with a self-loop |
| 2 followed by 3s | 85184, 131648, 133760, 133856, 133860, then a self-loop |
| 7s | 304228, 311972, 312324, 312340, 312341, then a self-loop |
| Exit zero | 14197 |

Only cell 6 and the exit cell succeed in this portion. This can be checked at the cell midpoints, since every target boundary is on the grid. Hence $s$ and $8s+1$ are successive hits, with at most six more rows before the next stage.

For clarity put $A_j$ equal to the nearest integer to $21y_j$, using the centered convention above. The successive values on this walk are 0 on the starting and zero cells, 2 on cell 85184, 3 on the rest of the second group, 7 on the third group and 0 at the exit. The update is
$$
           z_{j+1}-z_j=B^j(A_j+21d_j-22A_{j+1}).
$$
The changes from $s+1$ through $8s+1$ are therefore precisely
$$
                         2s+1,\quad 2s+2,\quad 4s+1,\quad 8s+1.
$$
Each stage has changes and hits within bounded distance of both ends when the six reset digits are included. Consequently
$$
                             \mu_{22}(21x)=2,\qquad G(x)=8.
$$
This is one explicit infinite system. Any common rational has eventually periodic digits and cannot have these growing gaps between changes.

The [independent check](scripts/check_cubic_windows.py) verifies all edges and labels of the repeating pattern and computes the first three blocks again from the actual integer remainders. The [record](checks/cubic_windows.txt) includes successive hits at 511 and 4089 with no intervening success.

[Cubic.lean](TwoPrimeWindows/Cubic.lean) checks the cell formulas and proves the whole failed walk of length $7s$ for every $s\ge7$, including success at the starting and exit cells and the six-digit reset. The centered-change calculation and the limiting exponents use the written argument above.

## A separate equality for middle-third strips

Take an even $B\ge2$, a fixed $L\ge0$ with $3\cdot2^L>B$, and test the open middle third at $2^hB^j$, $0\le h\le L$. Let success mean at least one visit in the row. For every noninteger $x$,
$$
                                G(x)=\mu_B(x).
$$
Indeed a sufficiently late failed interval $[m,n]$ gives one integer $a$ with $3|a|<B^m$ agreeing modulo $2^L B^n$, by consecutive divisibility and the strict strip inequality. Conversely agreement modulo $B^n$ with $|a|\le B^m$ forces every row from $m+2$ through $n-L$ to fail. The first two rows give $3|a|<B^{m+2}$, and $2^hB^j\mid B^n$ on the indicated interval. These bounded end losses leave the limiting ratio unchanged.

[StripGaps.lean](TwoPrimeWindows/StripGaps.lean) proves both finite implications and the equivalence of unbounded excess at each rational slope. Explicitly, for every $P,Q$ with $Q>0$, the property of having arbitrarily late intervals with both $n-m$ and $Qn-Pm$ arbitrarily large is equivalent for failed intervals and for integer approximations. For a slope strictly below either limsup and above one the corresponding excess is unbounded. Strictly above it the excess is bounded. This gives the displayed equality by density of rational slopes, also at 1 and infinity.

## Scope

The graph and dimension results are written proofs. The Lean equivalence just described concerns middle-third strips. The finite computations establish the parameters of the displayed examples. They are unnecessary for the abstract theorem.
