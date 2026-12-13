# A bounded additive error is impossible

[Scalar recognition](OPTIMAL_SAMPLING.md) · [Original paper](output/pdf/Two_Prime_Windows.pdf) · [Proof guide](PROOFS.md)

This supplement answers the first question on page 37 of the paper. For the middle third the leading term $\log_3 X$ is sharp, but a recognizing schedule must incur an **unbounded** extra cost. A fixed number of additional tests can never suffice.

## The statement

Let $s\ge3$ be an integer, $\mathcal Q$ a set of distinct positive integers, and $N(X)=\#\{q\in\mathcal Q:q\le X\}$. A compatible residue system is an element $x$ of $\widehat{\mathbb Z}$. Write $t_q(x)$ for its least nonnegative residue divided by $q$, viewed on the circle, and $\|t\|$ for distance to zero there. A test is positive if $\|t_q(x)\|>1/s$. In particular both endpoints are allowed when we say a test is negative.

The schedule recognizes the signed integers if finitely many positive tests are equivalent to $x\in\mathbb Z$.

**Theorem.** Suppose the schedule recognizes the signed integers and $\sum_{q\in\mathcal Q}1/q<\infty$. Then
$$
             \boxed{\displaystyle
                 \lim_{X\to\infty}\bigl(N(X)-\log_s X\bigr)=+\infty .}
$$

In particular **no recognizing schedule** satisfies $N(X)\le\log_s X+O(1)$ for all large $X$. Indeed even $N(X)=O(\log X)$ implies the summability hypothesis by dyadic grouping.

More strongly, if the reciprocals are summable and the displayed difference is bounded above along any sequence tending to infinity, continuum many profiles with no common rational pass **every** test. Here a rational profile means one rational in every component. Among global profiles that forces an ordinary integer.

The [construction in the original note](OPTIMAL_SAMPLING.md) gives a recognizing schedule with $N(X)=\log_s X+O_s(\sqrt{\log X})$. The [tree construction](TREE.md) gives $O_s((\log X)^{1/3})$ surplus. The [two-chain construction](PAIRED.md) gives $O_s(\log\log X)$. The [power interval theorem](POWER_GAPS.md) proves sharp order for schedules with a cut in every sufficiently late interval $(X,X^L]$ for fixed integer $L\ge2$. The unrestricted order remains open. The [partial recovery argument](PARTIAL.md#4-why-3-holds) also proves the limit assertion when every fixed integer divides every sufficiently late test, or when zero is isolated. The general case with divergent reciprocal sum remains open.

**Further results.** [Cuts and divisibility](CUTS.md) gives an explicit lower bound from the number of common multiples and a matching square-root estimate for a class of schedules. [Ternary words](TERNARY.md) reduces the corresponding question for a larger class to an asymptotic covering problem.

**Without summability.** [The recovery inequality](RECOVERY.md#2-the-bound) proves that for every $\varepsilon>0$, the surplus is eventually at least $-\varepsilon\log\log X$, even for a schedule with divergent reciprocal sum. It also gives a positive lower bound of order $\log\log X$ under a condition on the time needed to recover past residues.

## Why the finite packing bound can be improved

The usual packing argument gives about $s$ possibilities per observation. Fix all but one coordinate of a compatible survivor. If that leaves a choice of remainders on the last circle, the possible centers have to be **strictly** more than $1/s$ apart. There can be at most $s-1$ of them.

The main point is to make this saving repeatedly without demanding any pattern of divisibility among the chosen moduli. Compactness gives finite sets of coordinates that certify the saving. Once one such set is fixed, choose the next distinguished coordinate outside it.

## Proof

### Step 1. An isolated integer

Let
$$
      K=\{x\in\widehat{\mathbb Z}:\|t_q(x)\|\le1/s
                                         \text{ for every }q\in\mathcal Q\}.
$$
This is a nonempty compact metric space. It contains zero and each constraint is closed. Recognition makes $K$ countable, so by Baire's theorem there is an isolated point $a\in K$, necessarily an ordinary integer. The proof below requires only that some ordinary integer be isolated in $K$.

Fix $Y>s(|a|+1)$. Choose an integer $M>0$ so that the only member of $K$ congruent to $a$ modulo $M$ is $a$. Enlarge $M$ to a multiple of every positive integer at most $Y$. Put $H=M\widehat{\mathbb Z}$ and, for $q\in\mathcal Q$ with $q>Y$, put
$$
                         \rho_q=1/s-|a|/q > 0 .
$$
Call these the late moduli. A recognizing set is infinite. If the set is finite, $K$ contains the entire kernel of reduction at its least common multiple and has no isolated point.

### Step 2. A finite witness for one strict saving

For each late modulus $p$ there is a finite set $F_p$ of other late moduli such that, for $x\in H$,
$$
 \left.\begin{aligned}
        \|t_q(x)\|&\le\rho_q &&(q\in F_p),\\
        \|t_p(x)\|&\le 1/s
 \end{aligned}\right\}
        \quad\Longrightarrow\quad t_p(x)=0 .                         \tag{1}
$$
The distinguished modulus $p$ need not be prime.

First impose the first line at *all* other late moduli. At those moduli both $a+x$ and $a-x$ pass by the triangle inequality. Small moduli see the same residues as $a$. At $p$, choose the sign that puts the two centered representatives on opposite sides of zero. The magnitude of their signed sum is the difference of the two magnitudes in absolute value, at most $1/s$. Thus one of $a+x,a-x$ lies in $K$ and agrees with $a$ modulo $M$. Isolation forces $x=0$.

The set of $x\in H$ with $0<\|t_p(x)\|\le1/s$ is compact, since $t_p$ takes only finitely many values. The open violations of the other inequalities cover it. A finite subcover proves (1). This is where the non-strict endpoint condition matters.

### Step 3. As many savings as desired

Choose any $k\ge1$. Successively choose distinct late moduli $p_1,\ldots,p_k$, always taking $p_j$ outside the union of all previous witness sets and previously chosen moduli. Fix a witness for each choice. Pick $X_0$ beyond this finite collection, including the witnesses. There is no bound asserted here on how large $X_0$ is.

For any $X\ge X_0$, increasing $X_0$ if necessary to ensure $X>2s|a|$, take the finite list
$$
           \mathcal H=\{0,M,2M,\ldots,\lfloor X/(2sM)\rfloor M\}.
$$
First process all late moduli up to $X$ other than the $p_j$. At each $q$, retain the candidates whose phases fall in one arc of length $\rho_q$. By averaging over translates of the arc, at least a fraction $\rho_q$ of the current list can be kept. This average can also be taken on the finite grid of denominator $sq$ using half-open arcs, since $sq\rho_q=q-s|a|$ is an integer. Every pair of retained elements now has distance at most $\rho_q$ at that coordinate.

Next process $p_1,\ldots,p_k$ in this order. At step $j$, all members of $F_{p_j}$ have been processed. For any pair $h,h'$ still in the list, $h-h'\in H$, so (1) shows that their residues at $p_j$ are equal or have circle distance **strictly greater** than $1/s$. There are at most $s-1$ distinct residues, since the successive circular gaps of $s$ or more such points cannot sum to one. Retain a most frequent residue. This keeps a fraction at least $1/(s-1)$, and the distance at that coordinate is now zero.

At most one candidate remains. Otherwise for $b=h-h'\ne0$ the profile $a+b$ passes every late test through $X$, agrees with $a$ below the cutoff, and passes every higher test because $|a+b|<X/s$. This contradicts isolation.

### Step 4. The lower bound

Multiplying the retained fractions and using $\rho_{p_j}\le1/s$ gives
$$
 \left(1+\left\lfloor \frac{X}{2sM}\right\rfloor\right)
    \left(\frac{s}{s-1}\right)^k
    \prod_{\substack{q\in\mathcal Q\\Y<q\le X}}\left(\frac1s-\frac{|a|}q\right)
       \le 1.                                                        \tag{2}
$$
This finite inequality already holds without any summability assumption. When the reciprocals are summable the product of $1-s|a|/q$ over all late moduli is a positive constant. Consequently for all $X\ge X_0(k)$,
$$
        N(X)-\log_s X
          \ \ge\ k\log_s\!\left(\frac{s}{s-1}\right)-C ,
$$
where $C$ is independent of $k$. Since $k$ was arbitrary the theorem follows.


## Strengthening. Continuum many counterexamples

Here we prove the stronger assertion about failing schedules. The distinction is important. An isolated member of an arbitrary countable survivor set need not itself be ordinary.

Suppose that $N(X_j)\le\log_s X_j+C$ along $X_j\to\infty$, that the reciprocal sum is finite, and, for a contradiction, that $K$ is countable. A finite schedule plainly has uncountably many survivors, so assume it is infinite.

### Choosing a summable survivor

Write
$$
                 D=\left\{z:\sum_{q\in\mathcal Q}\|t_q(z)\|<\infty\right\}.
$$
It is an additive subgroup and contains every ordinary integer by the reciprocal sum assumption. The closure of $K\cap D$ is a nonempty countable compact space inside $K$. An isolated point of this closure lies in the dense subset $K\cap D$. Choose one and call it $a$. There is an $M$ isolating $a$ **within $K\cap D$** by congruence, as before.

Now choose $Y$ so that $\|t_q(a)\|<1/(2s)$ for all late moduli, enlarge $M$ to include the small moduli, and use
$$
              \rho_q=1/s-\|t_q(a)\|,\qquad H=M\widehat{\mathbb Z}.
$$
In particular $\prod_{q>Y,\,q\in\mathcal Q}s\rho_q>0$. The radii here need not be those of the finite proof.

### A probability law with bounded density

Independently choose $x$ with Haar probability on $H$ and $u_q$ uniform on the closed arc $I_q=[0,\rho_q]$ for each late $q$. Put
$$
                             y_q=t_q(x)+u_q\pmod1 .
$$
The law of $y$ has bounded density relative to product circle Haar probability.

Indeed, first choose $x=h$ uniformly from $0,M,\ldots,\lfloor X_j/(2sM)\rfloor M$, and keep only coordinates through $X_j$. The translated boxes are disjoint. An intersection for $h\ne h'$ would put $a+(h-h')$ in $K\cap D$. Small coordinates are fixed, the box controls all late ones up to $X_j$, and above $X_j$ the two contributions have distances less than $1/(2s)$ and at most $1/(2s)$. This contradicts relative isolation.

The resulting density is bounded above by
$$
     \left[
       \left(1+\left\lfloor X_j/(2sM)\right\rfloor\right)
       \prod_{\substack{q\in\mathcal Q\\Y<q\le X_j}}\rho_q
     \right]^{-1}=O(1).
$$
Project to any fixed finite set of late coordinates. Uniform multiples of $M$ in the list become uniform modulo their common period, exactly the projected Haar distribution on $H$ in the limit. Thus the same bound holds for every finite marginal of $y$, with one common constant. By the monotone class theorem it holds for the full law.

### Why the fibers are still small

Fix $p>Y$ among the tested moduli. A nonsummable difference $z\in K\setminus D$ almost surely cannot preserve every other coordinate of the noise box. The probability that $u_q+t_q(z)\in I_q$ for all late $q\ne p$ is
$$
     \prod_{\substack{q\in\mathcal Q\\q>Y,\,q\ne p}}
          \max\left(0,1-\frac{\|t_q(z)\|}{\rho_q}\right)=0 .
$$
The equality on each factor is the overlap length of two arcs shorter than half a circle, divided by their length. The product vanishes because removing finitely many terms leaves a divergent distance sum. There are only countably many pairs $p,z$ under the supposition on $K$.

The set of $(x,u)$ avoiding all these null events is Borel and has full probability. Take a compact subset of positive probability by inner regularity. Its continuous image $E$ in the product of circles is compact and has **positive Haar measure** by the bounded density just proved.

Fix every coordinate of $E$ except $p$. Consider two representations $y=t(x)+u$, $y'=t(x')+u'$ from the chosen compact subset in this fiber. Put $z=x-x'$. Then $z\in H$ and $u_q+t_q(z)=u'_q$ for late $q\ne p$. If $\|t_p(z)\|\le1/s$, we have $z\in K$ since all remaining distances are bounded by $\rho_q$, or zero at small moduli. Our removal of null events gives $z\in D$. Choose the sign at $p$ as in Step 2. One of $a\pm z$ lies in $K\cap D$ and agrees with $a$ modulo $M$. Hence $z=0$.

Thus distinct $p$-centers in this fiber are more than $1/s$ apart. The fiber lies in at most $s-1$ arcs of length $\rho_p$, so its measure is at most $(s-1)/s$.

### Contradiction by finite cylinders

Let $E_n$ be the full cylinder over the projection of $E$ onto the first $n$ late coordinates. Compactness gives $E_n\downarrow E$. For any later coordinate $p$, the cylinder $E_n$ leaves $p$ entirely free. Integrating the fiber estimate in that coordinate yields
$$
           \operatorname{vol}(E)\le (1-1/s)\operatorname{vol}(E_n).
$$
Taking $n\to\infty$ contradicts positive measure. Therefore $K$ is uncountable. An uncountable compact metric space contains a Cantor set, and removal of the countably many ordinary integers still leaves continuum many nonrational systems.

## Scope of verification

The first theorem and the unconditional no-bounded-cost corollary are formalized. The integer form in [SecondOrder.lean](TwoPrimeWindows/SecondOrder.lean) is
$$
             \forall K\in\mathbb N\ \exists L\ \forall X\ge L,\qquad
                        KX<s^{N(X)}.
$$
Taking logarithms gives the stated limit. The hypothesis `Rigid` only asks that every profile passing **all** tests be ordinary. The hypothesis `SummableTails` is the finite Cauchy criterion. For every integer $c\ge0$, some $Y\ge c$ gives $\sum_{Y<q\le X,\,q\in\mathcal Q}c/q\le1/2$ for all $X$. The corollary `no_bounded_cost` has no reciprocal hypothesis and gives a violation above any cutoff.

| Step | Lean proof |
|---|---|
| Isolation and finite witnesses | [CostIsolation](TwoPrimeWindows/CostIsolation.lean) constructs nested residue classes in place of Baire's theorem. [ResidueLimit](TwoPrimeWindows/ResidueLimit.lean) extracts a cluster point for the finite witness. |
| Ordinary and strict packing | [CostPacking](TwoPrimeWindows/CostPacking.lean) counts grid points in **closed** arcs. The extra endpoint gives $\#R\,(q+1)\le sq$ for a set $R$ of separated residues. |
| Repetition and final uniqueness | [CostSelection](TwoPrimeWindows/CostSelection.lean) keeps track of every witness cutoff and the surviving integer shifts. |
| Finite estimate | [CostEstimate](TwoPrimeWindows/CostEstimate.lean) bounds the relative loss of a product by the sum of the losses. With $k$ savings and total loss at most $1/2$ it gives $Xs^k<4sM(s-1)^k s^{N(X)}$. |
| Divergence and corollary | [SecondOrder](TwoPrimeWindows/SecondOrder.lean) uses an elementary power inequality and a telescoping reciprocal bound. |

See the [axiom audit](checks/lean.txt). The continuum alternative in the second half of this note remains a written proof. Neither argument supplies a general rate at which the surplus must grow.
