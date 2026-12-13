# The optimal number of central-interval tests

At a modulus $q$, let $t_q(x)$ be the least nonnegative residue of a compatible system $x\in\widehat{\mathbb Z}$, divided by $q$. Write $\|y\|$ for distance to the nearest integer. For a fixed integer $s\ge3$, a test is positive when $\|t_q(x)\|>1/s$. In particular endpoints do not count.

A set $\mathcal Q$ of positive integers **recognizes** if the only systems with finitely many positive tests are the ordinary signed integers. These always have finitely many positives since $\|t_q(a)\|\le |a|/q$.

**Theorem.** Let $N(X)=\#\{q\in\mathcal Q:q\le X\}$.

- Every recognizing set satisfies $\liminf_{X\to\infty} N(X)/\log_s X\ge1$.
- There is an explicit recognizing set with $N(X)=\log_s X+O_s(\sqrt{\log X})$. Every fixed integer divides all sufficiently late moduli.

The count refers to distinct moduli, regardless of how they are grouped. This determines the leading constant. A finite transcript alone always agrees with an ordinary integer modulo the least common multiple.

**New lower bound.** The [second-order proof](SECOND_ORDER.md) shows that under summability of the reciprocals the surplus $N(X)-\log_s X$ must tend to infinity. This rules out a bounded additive error for every recognizing set, as a logarithmic count already implies that summability.

**Improved upper bound.** The [tree construction](TREE.md) reduces the surplus to $O_s((\log X)^{1/3})$. The [two-chain construction](PAIRED.md) improves the bound to $O_s(\log\log X)$. This page gives the first construction.

## Lower bound

The systems passing **all** tests form a nonempty compact set $K$. Each individual condition is closed and the space of compatible residues is a closed subset of a countable product of finite sets. Recognition implies that $K$ is countable. By the Baire category theorem, some singleton has interior in $K$. Call its member $a$.

Choose $Y>s|a|$. There is a positive integer $M$ such that the only member of $K$ congruent to $a$ modulo $M$ is $a$. Enlarge $M$ to a multiple of every positive integer at most $Y$.

For $X>2s|a|$ and each nonnegative multiple $h$ of $M$ up to $X/(2s)$, place the following translated box in a product of circles.

$$
\prod_{\substack{q\in\mathcal Q\\Y<q\le X}}\left(\frac{h}{q}+[0,1/s-|a|/q)\right) \pmod1.
$$

The boxes are disjoint. If two overlap, their difference $b=h-h'\ne0$ satisfies $\|b/q\|<1/s-|a|/q$ throughout that range. Then $a+b$ passes all those tests. It agrees with $a$ at smaller moduli and $|a+b|<X/s$ takes care of the larger ones. This contradicts isolation.

Comparing volumes now gives

$$
\left(1+\left\lfloor\frac{X}{2sM}\right\rfloor\right)
\prod_{\substack{q\in\mathcal Q\\Y<q\le X}}(1/s-|a|/q)\le1.
$$

Bound each factor below by $1/s-|a|/Y$, take logs, send $X$ to infinity, then $Y$ to infinity. This gives the claimed lower bound. When $\sum_{q\in\mathcal Q}1/q<\infty$, keeping the separate factors gives $N(X)\ge\log_s X-O_{\mathcal Q,s}(1)$.

## The block lemma

Let $d\ge1$, $D=s^d$, $T=(D-1)/(s-1)$, $R=T+1$, and $Q=RA$, with $s^{d-1}\mid Q$. Suppose $a$ represents $x$ at $A$ and $|a|<A/D$. If all $d$ tests at $Q,Q/s,\ldots,Q/s^{d-1}$ are negative, then the **same** $a$ represents $x$ at $Q$.

Indeed, for $y=t_Q(x)$, the phases are $s^i y$ modulo one. At each step a negative test lets us write the current value as $((s-1)e+z)/s$, with $e\in\{0,1\}$ and $0\le z\le1$. Carrying 1 as a remainder is permitted. After $d$ steps,

$$
Dy=(s-1)u+z,\quad 0\le u\le T,\quad u\in\mathbb Z,\quad
Ry=u+\frac{(s-2)u+Rz}{D}.
$$

Write $v=(s-2)u+Rz$. Then $u\le v\le D-(T-u)$. Since $Ry\equiv a/A\bmod1$, either $v<1$ or $D-v<1$. The first forces $u=0$ and $Ry=a/A$. The second forces $u=T$ and $Ry=R+a/A$. This proves the lemma, including the endpoints. The [formal proof](TwoPrimeWindows/RadixBlock.lean) ends at `Radix.propagate`.

## Explicit schedule

Set $c=\lceil\log_2 s\rceil$ and $Q_0=1$. For each $k\ge1$, use $w_k=1$, $h_k=c+1$ except at powers $k=2^j$, where $w_k=j+1$, $h_k=ck$. Put

$$
A_k=2^c s w_k Q_{k-1},\qquad R_k=1+\frac{s^k-1}{s-1},\qquad Q_k=R_k A_k.
$$

Take the union of the following lists over all $k$.

$$
A_k/2^i\quad(0\le i\le h_k),\qquad Q_k/s^i\quad(0\le i<k).
$$

Since $A_k$ is a multiple of $2^{ck}s^k\prod_{i\le k} w_i$, the divisions are exact and every term is divisible by $(1+\lfloor\log_2 k\rfloor)!$. Thus every fixed modulus divides every term of sufficiently late lists.

## Proof of recognition

Assume finitely many positive tests. At all sufficiently late moduli the inequality is strict. Indeed an endpoint at $q$ requires a representative $\pm q/s$. An endpoint at a multiple of $sq$ would then reduce to zero modulo $q$, an impossibility.

At consecutive doubles $m,2m$, the two short representatives agree because their difference is divisible by $m$ and has size $<3m/s\le m$. Thus at the first list for $k$ there is one common representative $a_k$ with $|a_k|<A_k/(s2^{h_k})$. Start at a sufficiently late power of two. Then $2^{h_k}\ge s^k$, so $|a_k|<A_k/s^k$ and the block lemma carries $a_k$ to $Q_k$.

Inductively suppose $a_{k-1}$ is valid at $Q_{k-1}$ with $|a_{k-1}|<A_{k-1}/s^{k-1}$. For all sufficiently large $k$, $A_k/2^{h_k}\le(s/2)Q_{k-1}$. This is equality at ordinary steps, and at powers of two follows from $2w_k\le 2^{c(k-1)}$. Consequently

$$
|a_k-a_{k-1}|<(1/2+1/s)Q_{k-1}<Q_{k-1}.
$$

Divisibility by $Q_{k-1}$ forces equality. Since $A_k\ge sA_{k-1}$, this gives $|a_k|<A_k/s^k$. Apply the block lemma again. Thus one integer represents the system at all sufficiently late $Q_k$, and hence everywhere.

## Cost

Through block $K$, the second lists have total size $K(K+1)/2$. Their entries are distinct because each list lies in $(A_k,Q_k]$. The first lists cost $O_s(K)$ in total, since the powers of two through $K$ sum to at most $2K$. Also

$$
\log_s Q_K=K(K+1)/2+O_s(K),
$$

by $s^{k-1}<R_k\le s^k$ and the formula for the product of the $w_i$.

If $Q_{K-1}\le X<Q_K$, the main lists from the first $K-1$ blocks lie below or at $X$. To bound possible contributions from later lists, observe that $A_k/2^{ck}>Q_{k-3}$ for all large $k$, since $Q_{k-1}/Q_{k-3}>s^{2k-5}$ and $2^c<s^2$. Counting all lists through $K+2$ suffices. The error is $O_s(K)=O_s(\sqrt{\log X})$, as claimed.

The packing argument, schedule and cost estimate above are written proofs. The axiom audit in [TwoPrimeWindows.lean](TwoPrimeWindows.lean) includes the formal block lemma.
