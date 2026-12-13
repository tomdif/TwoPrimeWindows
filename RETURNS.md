# How quickly do restricted digits return to zero?

[Tree construction](TREE.md) · [Finite problem](TERNARY.md) · [Cost at cuts](CUTS.md)

**Stronger estimate.** The [near-quadratic argument](QUADRATIC.md) sharpens the cubic bound below to $O_{b,r}(d^2\log^4(2d))$ and determines the exponent of $E_s(v)$. This page gives a shorter proof of the first polynomial bound, the finite comparison theorem and the transfer from cuts to a covering problem.

## A polynomial bound

Write $\|y\|$ for distance to the nearest integer, applied coordinate by coordinate on the torus. Let $d\ge1$ and let $b,r\ge2$ be integers. Consider any sequence $x_0,\ldots,x_{v-1}$ in $(\mathbb R/\mathbb Z)^d$ with
$$
              x_{j+1}=a_j x_j,\qquad a_j\in\{2,\ldots,b\}.
$$
No rationality or genericity assumption is imposed on the initial point.

**Theorem.** If
$$
                    v\gg_{b,r} d^3\log^3(2d),
$$
some **nonempty** subset $J\subseteq\{0,\ldots,v-1\}$ satisfies
$$
              \left\|\sum_{j\in J} x_{j,i}\right\|<1/r
                    \quad\text{for every }1\le i\le d .
$$
The symbol $\gg_{b,r}$ here means greater than a sufficiently large constant depending only on $b,r$ times the displayed expression. An explicit sufficient length appears below. At constant multiplier $b$, this finds an integer written with digits $0,1$ in base $b$ which takes the initial point into a prescribed neighborhood of zero.

For the [extra multipliers](TERNARY.md#the-finite-problem) detecting all ternary words with digits $0,2$, this yields
$$
                  \boxed{\displaystyle
            \frac{v^{1/3}}{\log(2v)}\ll E(v)\ll\sqrt v.}
$$
In particular $E(v)$ grows faster than every fixed power of $\log v$. The lower bound from the $v+1$ consecutive partial sums alone was $\lceil\log_3(v+1)\rceil$.

**Scope.** This is a bound for simultaneous approximation, also called a return to a Bohr neighborhood. [Pohoata's missing-digit difference problem](https://pohoatza.wordpress.com/2021/09/07/difference-sets-without-integers-missing-digits/) concerns arbitrary sets avoiding those differences. We use the special form of a simultaneous approximation constraint. The theorem does not give a comparable density bound for arbitrary sets.

## Proof

The idea is to restrict the available positions as long as no return has been found. A Fourier coefficient with negative real part identifies a direction in which few positions are far from zero. We discard those positions, then discard a short end of each surviving run so that even the **sum** of the deviations in this direction is small. Later directions cannot be signed sums of earlier ones.

### 1. A short frequency with negative real part

Use the integers
$$
  h=\lceil\log_2(2r)\rceil,\qquad H=(h+4)d,\qquad
  B=4rH,\qquad M=2b^2H .
$$
Given a set $I$ of at least $H$ available positions, suppose no nonempty subset of $I$ gives the required return. We claim there is a vector $k\in[-B,B]^d\cap\mathbb Z^d$ for which
$$
   \operatorname{Re}\prod_{j\in I}
             \frac{1+\exp(2\pi i\, k\cdot x_j)}2\le-2^{-H},
   \qquad
   \#\{j\in I:\|k\cdot x_j\|\ge1/(2b)\}\le M .                  \tag{1}
$$

Here are details of the cutoff in frequency. On $\mathbb R/\mathbb Z$ take the tent
$$
     f(t)=\max(1-2r\|t\|,0).
$$
It is $2r$ times the convolution of the indicator of $[-1/(4r),1/(4r)]$ with itself. Its Fourier coefficients are nonnegative, sum to $f(0)=1$ and have constant term $1/(2r)$. Indeed they are squared interval coefficients times $2r$ and are absolutely summable.

Let $m=2H$. Convolve $f$ with $m$ copies of the uniform probability density on $[-1/(4rm),1/(4rm)]$, giving $g$. We have $0\le g\le1$, with $g(t)=0$ for $\|t\|\ge1/r$ including equality. The Fourier coefficients are
$$
       \widehat g(u)=\widehat f(u)
          \left(\frac{\sin(\pi u/(2rm))}{\pi u/(2rm)}\right)^m ,
$$
with the continuous value at zero. They are nonnegative since $m$ is even. Their mass outside $[-B,B]$ is at most $2^{-m}$ because $B=2rm$ and $1/\pi<1/2$.

Use $G(y)=\prod_{i=1}^d g(y_i)$. Its coefficients have total mass at most one, mass outside the box at most $d2^{-2H}$, and constant term $(2r)^{-d}\ge 2^{-hd}$. If $Y$ is a uniform random subset sum from $I$ (each digit included independently with probability $1/2$), the assumption gives
$$
  2^{-H}\ge\mathbb E\,G(Y)=
          \sum_{k\in\mathbb Z^d}\widehat G(k)\,
          \operatorname{Re}\prod_{j\in I}
                 \frac{1+\exp(2\pi i\, k\cdot x_j)}2 .
$$
Indeed only the empty subset can contribute. Since $2^{-hd}>2\cdot2^{-H}+d2^{-2H}$, a frequency inside the box satisfies the first inequality of (1).

For $0\le t\le1/2$, $\cos(\pi t)\le \exp(-2t^2)\le 2^{-2t^2}$. This follows from $1-\cos(\pi t)=2\sin^2(\pi t/2)\ge 2t^2$. The product in (1) has modulus $\prod_{j\in I}\cos(\pi\|k\cdot x_j\|)$. Each position in the second part of (1) thus contributes at most $2^{-1/(2b^2)}$. The modulus is at least $2^{-H}$, proving that bound.

### 2. Removing positions

Put
$$
     R=4d\,\lceil\log_2(8Bd)\rceil,\qquad
     L=\lceil\log_2(8R(1+RM))\rceil .
$$
Here is an explicit sufficient length.
$$
                  v\ge H+R\big(M+(1+RM)L\big).                    \tag{2}
$$

Start with $I=\{0,\ldots,v-1\}$. Suppose for a contradiction that no nonempty subset gives the required return. Repeat the following procedure $R$ times.

1. Choose $k$ as in (1). Delete the at most $M$ positions with $\|k\cdot x_j\|\ge1/(2b)$.
2. In every maximal run of consecutive remaining positions, delete the last $L$ positions, or the whole run if shorter. Call the remaining set $I'$.

There are at most $1+RM$ runs at every stage, since each deletion in the first step increases their number by at most one and trimming a run at its end cannot increase that number. Thus (2) leaves at least $H$ positions for each application of (1).

To see what the trimming accomplishes, let $t_j$ be the centered representative of $k\cdot x_j$ in a run after step 1. Then $|t_j|<1/(2b)$, so on consecutive members $t_{j+1}=a_jt_j$ as **real numbers**. There is no carry. Working backwards from the last member of the run gives geometric decay by at least $1/2$ per step. The sum of the absolute values retained from this run is at most $2^{-L}/b$. Hence
$$
                   \sum_{j\in I'}\|k\cdot x_j\|
                     \le (1+RM)2^{-L}/b<1/(8R).                    \tag{3}
$$
This remains true on every subset of $I'$. Replace $I$ with $I'$.

### 3. Too many distinct sums

Let $k_1,\ldots,k_R$ be the frequencies chosen in order. At step $t$ suppose $k_t$ is a signed sum of the earlier frequencies with coefficients in $\{-1,0,1\}$. By (3) and the triangle inequality,
$$
                    \sum_{j\in I}\|k_t\cdot x_j\|<1/8.
$$
Every subset sum of these scalar phases is within $1/8$ of zero. The real part of its exponential is positive, contradicting (1) after averaging over the subsets. Thus no such representation is possible.

The $2^R$ subset sums of the **frequency vectors** must be distinct. An equality between two would express the last vector on which they differ as just such a signed sum. But the sums all lie in the integer box $[-RB,RB]^d$ and
$$
                  2^R>(2RB+1)^d .
$$
Indeed for $u=\lceil\log_2(8Bd)\rceil$ we have $2RB+1\le u 2^u+1<2^{4u}$. This contradiction proves (2). Since $H,M,B=O_{b,r}(d)$, $R=O_r(d\log(2d))$ and $L=O_{b,r}(\log(2d))$, the claimed order follows.

## Application to the extra multipliers

For any integer $s\ge3$ let $E_s(v)$ denote the least number of multipliers needed to detect all nonzero length-$v$ base-$s$ words with digits $0,s-1$. Detection at $u$ means $\{uk/s^v\}\in[1/s,1-1/s)$, and $E_3(v)=E(v)$.

Given $d$ such multipliers $u_1,\ldots,u_d$, set
$$
     x_0=\frac{s-1}{s^v}(u_1,\ldots,u_d)\pmod 1,\qquad x_j=s^j x_0.
$$
A nonempty return with $b=r=s$ would yield the undetected word $(s-1)\sum_{j\in J}s^j$. Strict distance below $1/s$ avoids any ambiguity at the two endpoints. Consequently
$$
                    v\ll_s d^3\log^3(2d).
$$
This gives the asserted lower bound for $E_s(v)$, using $E_s(v)\le v$ (use the multipliers $(s-1)s^i$ for $0\le i<v$ and the lowest nonzero digit). The [tree construction](TREE.md#1-a-tree-of-positive-sums) with padding gives $E_s(v)\ll_s\sqrt v$. In particular quadratic dependence on the dimension in the return theorem would be best possible when $b=r=s$.

## Real coordinates and test moduli

Let $K$ run over all nonzero length-$v$ base-$s$ words with digits $0,1$, and put $n=s^v$. Define three minima.

| Symbol | Allowed coordinates $x$ | A word is caught if some coordinate satisfies |
|---|---|---|
| $D_s(v)$ | Any real number | $\{Kx\}\in[1/s,1-1/s]$ |
| $G_s(v)$ | $x=(s-1)u/n$ for integer $u$ | $\{Kx\}\in[1/s,1-1/s]$ |
| $E_s(v)$ | $x=(s-1)u/n$ for integer $u$ | $\{Kx\}\in[1/s,1-1/s)$ |

The first minimum is the least dimension in which a length-$v$ constant expansion orbit can avoid the strict return. The last is the extra-multiplier problem. These definitions give
$
    D_s(v)\le G_s(v)\le E_s(v)\le 2G_s(v),\qquad
    E_s(v)\le 2D_s(v)+\mathbf 1_{s=3}.
$
For the first chain, use both signs of each grid coordinate to handle the closed upper endpoint. For the second estimate use $\lfloor nx\rfloor/n$ and $(\lfloor nx\rfloor+1)/n$ for each real coordinate. Both are allowed since $s-1$ is invertible modulo $n$. Multiplication by $K$ separates these lifts by $K/n<1/(s-1)$. If this gap is strictly smaller than $1-2/s$, a point of the closed interval between them guarantees a rounded coordinate in the half-open interval, using a common integer translate of the target. For $s\ge4$ this always works. For $s=3$ the only remaining words have $K/n\ge1/3$, all caught by $1/n$ because $K/n<1/2$.

**Exact threshold for one coordinate.** All three minima equal one precisely when $1\le v\le s-2$. For sufficiency take $x=(1+s+\cdots+s^{v-1})/s^v$. The individual phases $\{s^j x\}$ are between $1/s$ and $1/(s-1)$, with the upper endpoint excluded. Their total is below $(s-2)/(s-1)<1-1/s$. Conversely, at $v=s-1$ the $s$ points $0,x,(1+s)x,\ldots,(1+s+\cdots+s^{s-2})x$ would be pairwise at distance at least $1/s$. They must be equally spaced, so $sx=0$ on the circle. The second and third points then coincide. Longer lengths contain this obstruction.

**A strict difference.** In base three the real and grid versions first differ at $v=3$. The two coordinates $13/36,19/39$ suffice over the reals. Enforcing the grid costs a third coordinate even with both endpoints included.

| Length $v$ | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| $D_3(v)$ | 1 | 2 | 2 | 3 | 3 | 4 |
| $G_3(v)$ | 1 | 2 | 3 | 3 | 4 | 4 |
| $E_3(v)$ | 1 | 2 | 3 | 3 | 4 | 4 |

The [exact search](scripts/check_returns.py) also covers other bases, with all witnesses in [the output](checks/returns.txt). For the real minimum it suffices by reflection to take $0\le x\le1/2$. Each word gives closed intervals with rational endpoints. Any coordinate seeing some words can move left to the latest left endpoint of the intervals containing it without losing any of those words. The search processes starts before ends at a tie. It then tries set covers in order of increasing size, branching on a required word. The two grid variants enumerate all $u$ directly. These finite calculations are separate from the asymptotic proof.

## Consequences for cost at cuts

Let $s$ be a prime power and take an unbounded sequence of [cuts](CUTS.md) $P_j$ in a recognizing schedule. Let $e_j=e(P_{j-1},P_j)$. Then
$$
             H(n)=n+\sum_{j=1}^n e_j^3\log^3(2+e_j),\qquad N(P_n)=O_{\mathcal Q,s}\big(nH(n)\big) .           \tag{4}
$$
The implicit constant may also depend on the chosen cuts.

To prove it, write $s=p^a$. At a late cut $A=P_{j-1}$ let $v$ be the greatest integer with $As^v\mid P_j$. If $v>0$, then $E_s(v)\le e_j$. This is the [finite-cover argument](TERNARY.md#from-a-schedule-to-a-finite-cover) in any base. Indeed, take a nonnegative isolated integer $z$ and $D=P_j/s^v$. For each nonzero index $k<s^v$, some $q$ in this block rejects $z+kD$. We have $q\nmid D$, so $\gcd(D,q)$ is divisible by at least the full $p$-part of $A$, which exceeds $sz$ for all sufficiently late cuts. The unperturbed phase $\{kD/q\}$ therefore lies in $[1/s,1-1/s)$. A phase strictly below $1/s$ has gap at least $\gcd(D,q)/(sq)>z/q$, and a phase at or above $1-1/s$ cannot enter the interval after adding $z/q$. For an extreme-digit word the rejecting multiplier $P_j/q$ cannot be a power of $s$.

The increment of $\operatorname{ord}_p P_j$ is less than $a(v+1)$. Thus $\operatorname{ord}_p P_n=O(H(n))$ by the bound on $v$. Each block has at most $1+\lfloor\operatorname{ord}_p P_j/a\rfloor$ members of its main chain and $e_j$ others. Summing proves (4).

Two cases follow.

- **Bounded average of $e_j^3\log^3(2+e_j)$.** Then $N(P_n)=O(n^2)$ and
$$
                   N(X)-\log_s X=\Omega(\sqrt{\log X}).
$$
  The [square-root construction](CUTS.md#4-a-construction-attaining-the-rate) meets this condition, so the bound is sharp. This weakens the former sufficient condition, a bounded average of $s^{e_j}$.
- **Bounded average of $e_j$.** Then $H(n)=O(n^3\log^3(2n))$ by $\sum e_j^3\le(\sum e_j)^3$. It follows that
$$
       \boxed{\displaystyle
       N(X)-\log_s X
          =\Omega\!\left(\frac{(\log X)^{1/4}}{(\log\log X)^{3/4}}\right).}
$$
  The [tree construction](TREE.md) satisfies this hypothesis and has surplus of order $(\log X)^{1/3}$.

For clarity, in both cases (4) is polynomial in $n$, and $P_n\ge2^n$. The reciprocal sum is therefore finite, by summing over blocks. For $P_n\le X<P_{n+1}$ the [cut rate](CUTS.md#1-what-happens-at-a-cut) gives surplus at least $n\log_s(s/(s-1))-O(1)$, and $\log_s X\le N(P_{n+1})+O(1)$. Inverting the respective upper bounds gives the displayed conclusions. In the second case one may assume $n\le\log X$ when inverting, since larger $n$ already suffices.

## What would remove the logarithmic gap?

A bound $E_s(v)\gg_s\sqrt v$ would give $\operatorname{ord}_p P_n=O(n^2)$ when $\sum e_j=O(n)$ and hence a sharp cube-root surplus in that class. It would suffice to prove a quadratic return theorem for a fixed radius and constant expansion, even just for the rational starting points above. Neither implication would by itself settle the unrestricted optimum.
