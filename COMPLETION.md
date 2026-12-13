# One set of positions for all subset sums

[Uniform probability](DENSITY.md) · [Length theorem](QUADRATIC.md) · [Sharp power](TREE.md)

## 1. Universal completion

Let $d\ge1$, $b,r\ge2$ be integers. Start at any point of the torus $\mathbb T^d$ and put $x_{j+1}=a_jx_j$, with $a_j\in\{2,\ldots,b\}$. Write
$$
 V=\{0,\ldots,v-1\}, \qquad S(A)=\sum_{j\in A}x_j,\qquad
 |z|_{\mathbb T}=\max_i\|z_i\|.
$$
Here $v$ can be arbitrarily large. Call $P\subseteq V$ a set of **correction positions** if
$$
 \forall C\subseteq V,\quad\forall A\subseteq V\setminus P,\quad
 \exists B\subseteq P,\qquad |S(A)+S(B)-S(C)|_{\mathbb T}<1/r.       \tag{1}
$$

**Theorem.** There is such a set with
$$
             \boxed{\quad |P|=O_{b,r}(d^2\log^4(2d)).\quad}
$$
It is chosen *before* the target $C$ and the fixed outside digits $A$. The target can be any attainable sum. There is no assertion about targets outside the set of subset sums.

In fact write $P=F\sqcup J$. One can copy the target on $F$ and then use fair independent choices on $J$. For every $C,A$ in (1), **more than** a $2^{-D}$ fraction of the $2^{|J|}$ choices succeed, where
$$
                         D=(\lceil\log_2(4r)\rceil+6)d.
$$

**All lengths at once.** The [prefix theorem](#7-one-finite-set-for-every-prefix) moves one more quantifier. A single finite set works for every length, with only its positions inside the word available.

### Four consequences of choosing the positions first

1. **Approximation by a sublist.** Set $A=\varnothing$. The subset sums of a single bounded sublist approximate every subset sum of the original list, in any dimension and uniformly in its length.
2. **Prescribed digits.** Set $C=\varnothing$. The return set projects onto the *whole* binary cube on the positions outside $P$. Those positions can be specified adversarially.
3. **Changing a word.** Start with any word and any attainable target. Only positions in $P$ need to change. For target zero this bounds the covering radius of the returning words in Hamming distance.
4. **Correlated digits.** Suppose each binary digit in $P$, conditional on all the other digits, takes either value with probability at least $\lambda>0$. There is no independence hypothesis. Conditional on any outside assignment of positive probability, every prescribed pattern on $P$ has probability at least $\lambda^{|P|}$ by the chain rule and averaging. Consequently every target in (1) is hit with probability at least $\lambda^{|P|}$. The exponent in the [independent-digit result](DENSITY.md#6-independent-digits-with-unequal-probabilities) therefore holds for this whole class of joint laws.

**Sharp power, even for just one target.** Take $b=r=s\ge3$. The [tree example](QUADRATIC.md#1-statement) gives arbitrarily large $d$ and $v\gg_s d^2$ with only the empty return. For the target $C=\varnothing$, a single prescribed one outside $P$ would contradict this property. Hence $P=V$ is necessary. Even the first consequence by itself forces $P=V$. Use $C=V$. If $S(B)$ approximates $S(V)$, then $V\setminus B$ returns, so $B=V$.

## 2. Stop before choosing a target

Use the kernel $G$, weights $\nu$ and frequency box of the [length proof](QUADRATIC.md#2-a-finite-positive-fourier-kernel). We recall the quantities on an input $I$.
$$
 \begin{aligned}
 t_j(k)&=\|k\cdot x_j\|,& w_j(k)&=\sin^2(\pi k\cdot x_j),\\
 T_I(k)&=\sum_{j\in I}t_j(k),& E_I(k)&=\sum_{j\in I}w_j(k),\\
 M_I&=\sum_{T_I(k)\le1/8}\nu(k),&
 \rho_I(k)&=\prod_{j\in I}(1-w_j(k)/2),\qquad
 Z_I=\sum_k\nu(k)\rho_I(k).
 \end{aligned}
$$
Thus $M_I\ge64\cdot2^{-D}$, $\sum_k\nu(k)\le1$ and $0\le G\le1$. Outside the open box, $G\le2^{-D}$.

We need the stopping criterion *inside* the [uniform count argument](DENSITY.md), with the parameters from its explicit version. Write $I^\circ=\{j:j,\ldots,j+H\in I\}$, and let $F_0$ be the loss bound in that argument. There is $I\subseteq V$ such that
$$
              |V\setminus I^\circ|+D\le F_0,
              \qquad Z_I<6M_I/5.                                    \tag{2}
$$
To see this, take a smallest reachable input with the accounting invariants. At every prefix the bound on the decrease of the *trimmed* size gives the first inequality. Any sparse operation would give a smaller reachable input. If $Z_I\ge6M_I/5$, all hypotheses of the regular operation therefore hold. The high modes have positive mass, so $I$ is nonempty. The regular operation would again reduce the input. This proves (2), with no word and no target used in the argument.

Put $F=V\setminus I$. We will copy the target on $F$, choose a smaller set $J\subseteq I$ of free positions, and allow *arbitrary* prescribed digits on $U=I\setminus J$.

## 3. Spending more layers once

The selection argument used logarithmically many layers at repeated steps. Here we use
$$
                           L'=2b^2D+1
$$
layers just once. Apply the [disjoint layer lemma](QUADRATIC.md#6-a-single-set-for-all-the-nested-inputs) to the one input $I^\circ$. It gives $A_0\subseteq I^\circ$ of size at most $duL'$, where $u$ is the exponent in the precision bound $2^u\delta\ge1$. Put
$$
 J=(I\cap N_H(A_0))\cup(I\setminus I^\circ),\quad U=I\setminus J,
 \qquad P=F\cup J.
$$
Every readout interval of a layer lies in $J$. Every $j\in U$ has a signed approximation using each layer. Moreover
$$
      |P|\le |V\setminus I^\circ|+(2H+1)duL'
         \le F_0+(2H+1)duL'.                                        \tag{3}
$$
The extra term is $O_{b,r}(d^2\log^2(2d))$.

Write $Q$ for the polynomial bound on the size of the candidate universe used to set the precisions. The numerical inequalities needed here are
$$
  |A_0|\le Q,\quad 20b(1+|P|)\le Q,\quad
  2Q\,2^{-H}+2Bd\delta\le 1/(100Q).
$$

**Claim.** For every frequency in the box,
$$
                    E_J(k)<2D\quad\Longrightarrow\quad b T_U(k)\le1/1000. \tag{4}
$$
Indeed, a nonzero carry costs at least $1/b^2$ energy. By disjointness some entire layer has zero carries on all its edges. Its starting phases have distance at most $2^{-H}$ from zero. Projecting the signed approximation for each omitted $j$ onto $k$ gives $t_j(k)\le1/(100Q)$. On each run of $U$ these distances grow at least twofold up to the last position, since $2bt_j<1$. There are at most $1+|P|$ runs. Thus
$$
                    bT_U(k)\le\frac{2b(1+|P|)}{100Q}\le1/1000 .
$$

If (4) applies, $E_U\le 8 T_U\le1/32$, so $\rho_U\ge\exp(-E_U)\ge31/32$. If $E_J\ge2D$, then $\rho_J\le\exp(-D)\le2^{-D}$. Summing these alternatives gives
$$
          Z_J\le(32/31)Z_I+2^{-D}\le (5/4)M_I+2^{-D}.                \tag{5}
$$
This proves that $J$ retains enough of the original cancellation.

## 4. Choose the exterior word last

Here is a slightly stronger formulation. For every shift $z\in\mathbb T^d$ satisfying
$$
                  \|k\cdot z\|\le bT_U(k)
                  \quad(k\in\mathbb Z^d)                           \tag{6}
$$
and every $C_J\subseteq J$, a uniform random subset $B_J$ of $J$ satisfies
$$
              \Pr\big(|z+S(B_J)-S(C_J)|_{\mathbb T}<1/r\big)>2^{-D}.  \tag{7}
$$
In particular (6) holds for any sum of the points of $U$ with integer coefficients between $-b$ and $b$.

**Proof.** For $T_I(k)\le1/8$ in the frequency box, $E_J(k)\le8T_I(k)\le1<2D$. Equations (4) and (6) give $\|k\cdot z\|\le1/1000$. For every $B_J\subseteq J$ we have
$$
      \|k\cdot(z+S(B_J)-S(C_J))\|
             \le 1/1000+1/8
$$
by cancellation on $B_J\cap C_J$. The real part of the character is at least $2/3$, since $1-2\sin^2(\pi t)\ge1-2(2/5)^2$ in this range.

Let $\psi(k)$ be the expectation of that character. For *every* $k$, the shift has unit modulus and the [ordinary product estimate](QUADRATIC.md#2-a-finite-positive-fourier-kernel) gives $|\psi(k)|\le\rho_J(k)$. Therefore $\rho_J(k)+\Re\psi(k)\ge0$ everywhere, and the sum is at least $4/3$ on the good frequencies. Average against $\nu$ and use (5).
$$
 \begin{aligned}
 \mathbb E\,G(z+S(B_J)-S(C_J))
     &\ge (4/3)M_I-Z_J\\
     &\ge M_I/12-2^{-D}> 2\cdot 2^{-D}.
 \end{aligned}
$$
The kernel is bounded by one and contributes at most $2^{-D}$ outside the open box. This proves (7).

To obtain (1), take $z=S(A)-S(C\cap U)$ and $C_J=C\cap J$. Use $B=(C\cap F)\cup B_J$. No restriction on the target or the outside word has entered the choice of $F,J,U$.

### Numerical bound

The [explicit loss in the exponent](DENSITY.md#an-explicit-bound-checked-in-lean) is $F_0=32^4 R$, where $R=C(b,r)d^2(1+\lfloor\log_{16}d\rfloor)^4$ is the verified length in the first theorem. In (3) the extra term is at most $R$, so we may take
$$
                          |P|\le (32^4+1) R .
$$
These constants are for verification. They far exceed the sizes useful in small examples.

## 5. An exact one-dimensional law

Let $m_b(v)$ be the worst, over all real starting points on one circle and all allowed multipliers $2,\ldots,b$, of the minimum size of $P$ in (1) at strict radius $1/3$. Then $m_b(0)=0$, and for all positive $v$,
$$
 \boxed{\displaystyle
          m_b(v)=1+\min\left(\left\lfloor\frac v2\right\rfloor,
                              \left\lfloor\frac{b+1}{3}\right\rfloor\right).}   \tag{8}
$$

**Two ways to succeed.** Write $t_j=\|x_j\|$. If $\sum_{j\in P}t_j>1/3$, the subset sums on $P$ alone cover the circle at strict radius $1/3$. Indeed, changing the signs of negative centered representatives translates the whole set of subset sums. Add the resulting nonnegative numbers until first passing $1/3$. The partial sums start at zero and stop at or below $5/6$. All gaps between successive points are at most $1/2$, and the wraparound gap is strictly less than $2/3$. This proves (1).

If instead $\sum_{j\notin P} t_j<1/3$, copy the target on $P$. Whatever happens outside, the error is less than $1/3$.

**Length bound.** Put $m=1+\lfloor v/2\rfloor$. Suppose every set of at most $m$ positions has sum at most $1/3$. If all terms are zero we are done. Otherwise put one positive term aside and split the remaining positions into two groups of size at most $m-1$. Each group has sum strictly less than $1/3$ by adding back the positive term. Leave one group outside and take the other together with the positive term. This argument works for any list on the circle.

**Multiplier bound.** Now put $m=1+\lfloor(b+1)/3\rfloor$ and again suppose every set of size at most $m$ has sum at most $1/3$. Mark each position before the last with $t_{j+1}<2t_j$. There is a nonzero carry at every mark, so $1\le b t_j+t_{j+1}$. If there were $m$ marks, summing this inequality over them would give
$$
                         m\le b/3+1/3<m
$$
because the successors are also $m$ distinct positions. Put every mark and the last position in $P$, and write $U=V\setminus P$. Since $2t_j\le t_{j+1}$ on $U$,
$$
               2\sum_U t_j\le\sum_V t_j-t_0,
               \qquad \sum_U t_j\le\sum_P t_j-t_0<1/3 .
$$
The last inequality uses $t_0>0$. When $t_0=0$ every term is zero.

**Sharp examples.** Write $k=m_b(v)-1$ using the proposed value in (8). If $k=0$, the one-term list $1/3$ requires one position. Otherwise put $q=3k$, take $x_0=1/q$ and use the constant multiplier $q-1$. This is allowed since $2\le q-1\le b$. The points alternate between $1/q$ and $-1/q$.

Take any $P$ of at most $k$ positions. Since $v\ge2k$ we can choose $k$ positions $U_0$ outside it. Let $C$ consist of the positive positions in $P\cup U_0$, and let $A$ consist of the negative positions in $U_0$. For any $B\subseteq P$, the numerator of $S(C)-S(A)-S(B)$ in units of $1/q$ is congruent to
$$
        k+\#\{\text{positive positions in }P\setminus B\}
         +\#\{\text{negative positions in }B\}.
$$
This lies in $[k,2k]$. All those residues fail, including both endpoints. This proves (8). The multiplier is allowed to vary over the class in the definition of $m_b$.

### Five powers of three modulo 29

Take $x_0=1/29$, multiplier 3 and $v=5$. In units of $1/29$ the points are $1,3,9,27,23$. Errors from $-9$ through $9$ are allowed.

With just position 2 (value 9), every target can be approximated from zero, and every exterior word can be completed to a return to zero. Yet if the exterior has sum 3 and the target is 22, the two possible final sums are 3 and 12. Both fail. None of the other single positions even covers all targets from zero. Positions 0 and 2 give sums $0,1,9,10$, whose allowed translates cover all 29 residues. At length eight, one position again suffices.

[Exact search](scripts/check_completion.py) · [Output including the failing pairs](checks/completion.txt)

## 6. The whole infinite orbit

In (1), let the word length grow without bound. There is a **single finite set** $P\subseteq\mathbb N$, with the same cardinality bound, such that for *all* finite $C,A\subseteq\mathbb N$ with $A\cap P=\varnothing$ one can find $B\subseteq P$ satisfying
$$
                      |S(A)+S(B)-S(C)|_{\mathbb T}<1/r .
$$
The stronger count holds with one choice of $J\subseteq P$ as well. In other words, (1) holds with this same $P$ in every sufficiently long prefix. The first prefix in which $P$ is available may depend on the initial point. A short word can be padded with zeros through that prefix.

**Proof.** Only finitely many frequencies enter the explicit kernel, independently of the length. For any one such $k$, either $t_j(k)=0$ for every sufficiently late $j$, or $2bt_j(k)\ge1$ infinitely often. Indeed, if every sufficiently late phase has $2bt_j(k)<1$, the distances double or more at every step thereafter. They are bounded by $1/2$, so they vanish on this tail.

Let $K_0$ be the bound for $|P|$. Take $n$ so large that the first type of frequency vanishes from $n$ on, while for each of the second type
$$
                         T_{[0,n)}(k)>K_0+1 .
$$
Construct $P,J$ at length $n$. For $U=[0,n)\setminus P$, every mode with $T_U(k)\le 1/8$ must be of the first type, since deletion of $|P|$ terms can cost at most $|P|/2$.

In (6) it suffices to test the frequencies of the kernel with $T_U(k)\le1/8$. Indeed that condition is only used for $T_I(k)\le1/8$, and $U\subseteq I$. For each frequency tested, enlarging $U$ to $[0,m)\setminus P$ for any $m\ge n$ leaves $T_U(k)$ unchanged. Hence every new shift from the longer word is admitted by exactly the same argument. Taking $m$ large enough to include any given $C,A$ proves the claim.

This reasoning also allows arbitrary integer coefficients at positions $j\ge n$ in a finite shift, since those positions contribute zero modulo one to every tested frequency.

## 7. One finite set for every prefix

Can one dispense with padding, even if the length is chosen after the positions?

**Prefix theorem.** For every infinite orbit as in Section 1, there is one finite $P\subseteq\mathbb N$ such that, with $V_n=[0,n)\cap\mathbb Z$,
$$
 \boxed{\displaystyle
 \forall n\ge0,\ \forall C\subseteq V_n,\ \forall A\subseteq V_n\setminus P,\
 \exists B\subseteq P\cap V_n,\quad |S(A)+S(B)-S(C)|_{\mathbb T}<1/r .} \tag{9}
$$
The bound is twice the explicit size bound in Section 4, still $O_{b,r}(d^2\log^4(2d))$. For each $n$, there is a free subset $J_n\subseteq P\cap V_n$ with the count (7) at that length. In particular the tree examples again force the power two.

This prescribes the positions in advance. The word $B$ may depend on the target and the entire exterior word at length $n$. It can change when the word is extended. The theorem does not require an irrevocable choice of the bit at time $j$.

### A common universe for all prefixes

First fix a horizon $N$. In [the capture argument](DENSITY.md#2-capturing-low-energy-frequencies), take the set of all positions $j<N$ for which **some** frequency $k$ in the box has
$$
                   E_{V_{j+1}}(k)\le Y,\qquad t_j(k)>\tau .
$$
The energy restriction is only imposed up to the position being tested. In each packing step take the *last* remaining position $j$ and a witnessing $k$. Every remaining position belongs to $V_{j+1}$, so removing those with $t_i(k)\ge\eta$ has the same cost as before. The packing proof still applies because later witnesses lie outside all earlier removals. Thus the set has the original polynomial size bound. Call it $W$.

For any $n\le N$, if $E_{V_n}(k)\le Y$, all phases outside $W$ in that prefix are at most $\tau$, by monotonicity of energy. Their total energy is small by the same run estimate. The common set $W$ lets the history of the one-position steps use a single alphabet throughout the next argument.

### Work from the longest word down

At length $n$, keep the current set $I\subseteq V_n$, its trim $I^\circ$ and the counters in the [deletion proof](DENSITY.md#3-conditional-probability-and-sparse-operations). Write $c$ for the cost charged by these counters, so $H+D+c\le F_0$. Keep a set $G$ of positions lost in paid steps. It is allowed to contain positions beyond the current prefix. Maintain
$$
 \begin{aligned}
 V_n\setminus G&\subseteq I,&
 V_{\max(n-H,0)}\setminus G&\subseteq I^\circ,\\
 |G|+|I|&\le H+|I^\circ|+2c .
 \end{aligned}                                                        \tag{10}
$$
Start with $n=N$, $I=V_N$, $G=\varnothing$, $c=0$.

* **Paid step.** While $Z_I\ge6M_I/5$, the proof of (2) supplies a strict reduction $I'\subsetneq I$. Each step pays $c'-c\ge |I^\circ|-|(I')^\circ|$. Add both $I\setminus I'$ and $I^\circ\setminus (I')^\circ$ to $G$. The left side of the size inequality increases by at most $|I^\circ|-|(I')^\circ|$. The right side increases by at least that much.
* **Free step.** Once $Z_I<6M_I/5$, record $I_n=I$. If $n>0$, remove the index $n-1$ from $I$ and decrease $n$ by one. The run count cannot increase. At most one trimmed position can disappear, and only if the removed index was present. The counters restrict to the shorter input and (10) holds with $G,c$ unchanged.

Continue down to length zero. Because $G$ only grows, both inclusions in (10) hold for every recorded $I_n$ with the final $G$. Also $|G|\le2F_0$. This is the step that bounds the **union** of the costs across all lengths.

### Readout intervals at the edge

The sets $V_n\setminus G$ are nested. Apply the simultaneous layer lemma to them with $2L'$ layers, where $L'=2b^2D+1$. It gives a common set $A_0$ of at most $2duL'$ positions. Set
$$
 P=G\cup N_H(A_0),\qquad J_n=I_n\cap P,\qquad U_n=V_n\setminus P=I_n\setminus J_n.
$$
Then $|P|\le2F_0+2(2H+1)duL'$.

For a given $n$, a layer can have a start $a$ with $a+H\ge n$. At most one layer has this defect, since starts in different layers are more than $H$ apart. In each consecutive pair of layers, keep one without the defect. Every retained start is in $I_n^\circ$ by (10) and the whole readout lies in $J_n$. Each $j\in U_n$ still has a signed approximation on every retained layer, even if $j$ is the very last index.

There are $L'$ usable layers. The proofs of (4) through (7) now apply at each $n$, with the doubled cost covered by the same precision parameters. This proves (9) up to the fixed horizon.

### Remove the horizon

For each $N$, take a set $P_N$ as just constructed. Among finite sets contained in $P_N$ for arbitrarily large $N$, choose a set $P$ of largest cardinality. Such a size exists by the uniform bound.

Fix $n$. For each of the finitely many $j\in V_n\setminus P$, maximality implies that $P\cup\{j\}\subseteq P_N$ only for bounded $N$. Beyond these bounds take $N\ge n$ with $P\subseteq P_N$. Then $P\cap V_n=P_N\cap V_n$, so every assertion for that length transfers, including the conditional count. This proves (9).

## 8. The exact prefix law on one circle

For strict radius $1/3$, the sharp worst-case size in (8) is **unchanged** if $P$ has to work at every prefix through $v$. On the infinite orbit the sharp size with all restrictions is
$$
                         1+\left\lfloor(b+1)/3\right\rfloor.          \tag{11}
$$
The finite lower bound follows by testing the full length alone. The infinite one follows by taking $v=2\lfloor(b+1)/3\rfloor$. The compactness argument in Section 7 passes any uniform finite upper bound to all lengths.

### Why this costs something on particular orbits

Start at $1/8$ and double. In units of eighths the first three points are $1,2,4$. At length two, with no correction, the empty word misses the target $3$. Either of the first two positions alone suffices by the small exterior criterion. At length three the last position alone covers the circle. Neither earlier position works alone. If only $1$ is selected, the target $4$ is missed from the empty word. If only $2$ is selected, the target $5$ is missed. Thus each individual minimum is at most one, yet two positions are required jointly.

The gap with the **last** length alone is unbounded. Take the alternating example in Section 5 with $k\ge2$, $q=3k$, $b=q-1$, through length $2k$. Then use multiplier $\lfloor q/2\rfloor$ once. The new point has distance $>1/3$, so it suffices by itself for the full word. The preceding prefix already requires $k+1$ positions.

The [exact computation](scripts/check_completion.py) finds 426 instances of a joint cost exceeding *every* individual minimum among 9,438 labelled small orbits. It keeps all admissible masks, extending each by both choices of the next bit. [Report](checks/completion.txt)

### Save one position before the first crossing

Write $k=\min(\lfloor v/2\rfloor,\lfloor(b+1)/3\rfloor)$ and $t_i=\|x_i\|$. Call a prefix light if every set of at most $k+1$ positions in it has total distance at most $1/3$.

**Lemma.** In a light prefix of length strictly less than $v$, at most $k$ positions can be selected so that the *unselected* total is strictly less than $1/3$.

First see why this suffices. If there is a first prefix that is not light, let $j$ be its last index. Keep the $k$ heaviest earlier positions, or all earlier positions if fewer are available. They minimize the unselected total and so work for all the earlier prefixes by the lemma. Now add $j$. The selected total is strictly greater than $1/3$, because any first crossing uses $j$ and at most $k$ earlier terms. Hence the circle is covered from now on. If no crossing occurs, apply the lemma before the last position and add that position. This works by the small exterior criterion throughout.

**Proof for the length bound.** When $k=\lfloor v/2\rfloor$, the shorter prefix has length at most $2k$. If there are more than $k$ terms, leave $k$ outside, keeping one positive term inside. Adding that term to the outside set proves strictness. If all terms vanish or the length is at most $k$, the conclusion is immediate. This part applies to arbitrary lists.

**Proof for the multiplier bound.** Take $k=\lfloor(b+1)/3\rfloor\ge1$, so $b\le3k+1$. Consider a nonempty light prefix ending at index $m$. We may assume $t_0>0$. Let $S$ be the positions $j<m$ where the centered carry is nonzero and $U$ the complement, including the last index. Write $T_A=\sum_{j\in A}t_j$. By the same summation as in Section 5, $|S|\le k$, since $1\le b t_j+t_{j+1}$ at each carry. On $U$ before the last index, $2t_j\le t_{j+1}$.

Whenever numbers $f_j$ equal $t_j$ on $U$ and $2t_j\le f_{j+1}$ on $U\setminus\{m\}$, summing gives
$$
 T_U+f_0+\sum_{j\in S} f_{j+1}\ \le\ \sum_{j\in S} f_j+2t_m.         \tag{12}
$$
Use $f=t$. If $|S|<k$, keep $S\cup\{m\}$. Then $T_U-t_m\le T_S+t_m-t_0<1/3$ by lightness.

It remains to handle $|S|=k$. Put $u=1/3-T_S$. Every $t_j$ in $U$ is at most $u$. Suppose $T_U\ge1/3$. Equation (12) with $f=t$ gives
$$
                         Z=\sum_{j\in S}t_{j+1}\le2t_m-u-t_0<u .
$$
In particular $u>0$. Apply (12) a second time with $f_j=\min(t_j,2u)$. It still applies since $t_j\le u$ on $U$. The clipping leaves every successor of a carry unchanged because its distance is at most $Z<u$. Also $f_0>0$. Thus
$$
 \begin{aligned}
 T_U &< 2(k+1)u-Z \\
     &\le 2(k+1)u-k+(3k+1)(1/3-u) \\
     &= 1/3-(k-1)u \le 1/3 .
 \end{aligned}
$$
Here the second line uses $k\le bT_S+Z$. This contradiction proves the lemma and the sharp prefix law.

### A limit on what can be fixed in advance

Even on one circle it is impossible to choose one setting of the correction bits that works unchanged at every stopping time for arbitrary exterior data. Use doubling from $1/3$. Beyond the last correction position, prescribe a single one against the zero target. Every partial sum is a multiple of $1/3$. To succeed strictly it must be zero modulo one, which cannot hold immediately before and immediately after that one.

## Verification guide

| Step | Lean source |
|---|---|
| The small score and the cost of the trimmed input | [ReturnBudget](TwoPrimeWindows/ReturnBudget.lean), `Budget.stable` |
| The Fourier estimate for a shifted sum | [ReturnShift](TwoPrimeWindows/ReturnShift.lean), `Kernel.shifted_many` |
| Selecting layers and preserving the score | [ReturnRetain](TwoPrimeWindows/ReturnRetain.lean), `Adequate.omitted` and `Spectrum.retain_score` |
| All shifts satisfying (6) | [ReturnControl](TwoPrimeWindows/ReturnControl.lean), `Kernel.control` and `Budget.select` |
| Cost, quantifier order and sharp obstruction | [ReturnCompletion](TwoPrimeWindows/ReturnCompletion.lean), `many_completions`, `universal_completion`, `approximate_sublist`, `full_projection` and `Avoids.all_ones` |
| The two one-dimensional upper bounds | [CircleCompletion](TwoPrimeWindows/CircleCompletion.lean), `Circle.length_bound` and `Circle.multiplier_bound` |
| The alternating witness and the exact law (8) | [CircleSharp](TwoPrimeWindows/CircleSharp.lean), `Circle.obstruction` and `Circle.sharp` |
| A single finite set for all finite words on the infinite orbit | [ReturnInfinite](TwoPrimeWindows/ReturnInfinite.lean), `lasting_controls`, `infinite_completions` and `infinite_completion` |
| All prefixes use one candidate universe | [ReturnCapture](TwoPrimeWindows/ReturnCapture.lean), `Orbit.capture_all` and [ReturnCapacity](TwoPrimeWindows/ReturnCapacity.lean), `Budget.Capacity.cover_all` |
| The shared budget (10) and the final readout | [ReturnTrace](TwoPrimeWindows/ReturnTrace.lean), `Budget.stable_prefixes` and [ReturnPrefixLayers](TwoPrimeWindows/ReturnPrefixLayers.lean), `Budget.certify_prefixes` |
| Compactness and all prefixes (9) | [ReturnPrefixes](TwoPrimeWindows/ReturnPrefixes.lean), `frequent_restrictions`, `prefix_controls`, `prefix_completions` and `prefix_completion` |
| Exact one-dimensional costs with every prefix required | [CirclePrefixes](TwoPrimeWindows/CirclePrefixes.lean), `Circle.full_jumps`, `Circle.prefix_sharp` and `Circle.infinite_sharp` |

The finite theorem (1), the stronger count (7), the exact scalar law (8) and the all-prefix theorems (9) and (11), and the padded infinite version are machine checked. The probability corollary has a written proof.
