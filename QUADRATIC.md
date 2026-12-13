# Simultaneous returns in nearly quadratic length

[Uniform proportion](DENSITY.md) · [Lean theorem](TwoPrimeWindows/ReturnTheorem.lean) · [Explicit bound](#an-explicit-version-checked-in-lean) · [Shorter cubic proof](RETURNS.md) · [Matching power in the construction](TREE.md) · [Applications to cost](#8-cost-at-cuts)

## 1. Statement

Let $b,r\ge2$ be fixed integers, $d\ge1$, and $x_0,\ldots,x_{v-1}\in(\mathbb R/\mathbb Z)^d$ satisfy
$$
                 x_{j+1}=a_j x_j,\qquad a_j\in\{2,\ldots,b\}.
$$
Write $\|t\|$ for distance to the nearest integer. A return is a nonempty set of positions $J$ with
$$
          \max_{1\le i\le d}\left\|\sum_{j\in J}x_{j,i}\right\|<1/r.
$$

**Theorem.** If there is no return, then
$$
                    \boxed{v\ll_{b,r} d^2\log^4(2d).}                 \tag{1}
$$
In particular, for $a_j=b$ this finds a positive integer with digits $0,1$ in base $b$ taking an arbitrary point of the torus into the prescribed neighborhood of zero.

**Sharpness of the power.** For every integer $s\ge3$ let $b=r=s$. The [tree construction](TREE.md#1-a-tree-of-positive-sums) gives examples with $v\gg_s d^2$ and no return. Indeed its extra multipliers $u_i$ give the coordinates $(s-1)u_i/s^v$ of $x_0$, and for every nonempty subset one coordinate of the sum has distance at least $1/s$ from zero. One can take $v=4^j$ with at most $C_s2^j$ coordinates and pad by zeros. Thus the exponent two in (1) cannot be decreased. Whether the logarithmic factor is needed remains open.

### Proof strategy

The difficulty is the cost of discarding positions. The [first proof](RETURNS.md#proof) deletes up to order $d$ individual positions on each of order $d\log d$ rounds. This can leave many separated runs of positions. Every later shortening of all the runs is then expensive.

We will use two different operations. When a low-energy frequency has a substantial phase, we make it negligible at every surviving position. In the other case, a weighted Fourier sum either pays for shortening all runs or locates a **single** position to delete. We bound the number of such deletions by choosing small sets of positions that work throughout a nested sequence. They can be constructed after the sequence is known. The deletion rule itself uses only the current and earlier data.

## 2. A finite positive Fourier kernel

Assume there is no return and $v\ge d$. All logarithms without a base are natural. Set
$$
 \begin{aligned}
      h&=\lceil\log_2(4r)\rceil,& D&=(h+6)d,& B&=16 r^4D,\\
      \alpha&=(4r)^{-d},& \mathcal B&=[-B,B]^d\cap\mathbb Z^d.
 \end{aligned}
$$
In particular $2^{-D}\le\alpha/64$.

We need a trigonometric polynomial $0\le G\le1$ on the torus with $G(y)\le2^{-D}$ whenever some $\|y_i\|\ge1/r$. The coefficients $\nu(k)$ in its exponential expansion will satisfy
$$
       \nu(k)\ge0,\quad \sum_{k\in\mathcal B}\nu(k)\le1,
       \quad \nu(0)=\alpha,\qquad \nu(k)=0\quad(k\notin\mathcal B).   \tag{2}
$$
All sums in the proof are finite.

### Construction

Write $e(t)=\exp(2\pi i t)$ and put
$$
      \phi(t)=\left(\frac{2+e(t)+e(-t)}4\right)^B
                       =\cos^{2B}(\pi t),\qquad M_0=B+1,\quad Q=4r M_0.
$$
The coefficients of $\phi$ are nonnegative and its frequencies are in $[-B,B]$. Write $c$ for its constant term. Since $Q>B$, geometric summation gives
$$
           \sum_{j=0}^{Q-1}\phi(t+j/Q)=Qc .
$$
In particular $Qc\ge1$ by taking $t=0$. Form
$$
         g(t)=\frac{1}{4rc M_0^2}
                  \sum_{i,j=0}^{M_0-1}\phi\big(t+(i-j)/Q\big).
$$
For each $j$ the inner sum over $i$ is at most $Qc$, so $0\le g\le1$. Translation averaging multiplies the coefficient at $k$ by
$$
              \frac{1}{4rc M_0^2}\left|\sum_{i=0}^{M_0-1} e(ki/Q)\right|^2 .
$$
Thus the coefficients remain nonnegative, with constant term $1/(4r)$.

When $\|t\|\ge1/r$, every argument of $\phi$ in this average has distance at least $1/(2r)$ from zero. Since $|\sin\pi y|\ge2\|y\|$, we get
$$
       g(t)\le (B+1)(1-1/r^2)^B\le (B+1)2^{-B/r^2}\le2^{-D}.
$$
For the middle inequality use $(1-1/r^2)^{r^2}\le1/2$ by Bernoulli's inequality applied to its reciprocal. For the last one put $z=B/(2r^2)=8r^2D$. Then $B+1\le z^2\le 2^z$ and $z\ge D$. Now take $G(y)=\prod_{i=1}^d g(y_i)$. Its coefficient sum is $G(0)\le1$, proving (2).

### A weighted sum and its maximum

For $k\in\mathbb Z^d$, a set $U$ of positions and a positive integer $t$ define
$$
 \begin{aligned}
   w_j(k)&=\sin^2(\pi k\cdot x_j),&
   E_U(k)&=\sum_{j\in U}w_j(k),\\
   \rho_U(k)&=\prod_{j\in U}(1-w_j(k)/2),&
   Z_U(t)&=\sum_k\nu(k)\rho_U(k)^t,\\
   M(U)&=\sum_{\sum_{j\in U}\|k\cdot x_j\|\le1/8}\nu(k).
 \end{aligned}
$$
Both $Z$ at fixed $t$ and $M$ can only increase on deleting positions. Also $\alpha\le M(U)\le1$. We will use
$$
           \exp(-E_U(k))\le\rho_U(k)\le\exp(-E_U(k)/2)
$$
from $-2z\le\log(1-z)\le-z$ for $0\le z\le1/2$.

**Shift inequality.** For any $l\in\mathbb Z^d$,
$$
                  \sum_k\nu(k)\rho_U(k-l)^t\le Z_U(t).               \tag{3}
$$
Indeed $1-\sin^2(\pi y)/2=3/4+(e(y)+e(-y))/8$ has nonnegative coefficients. Therefore $\rho_U(k)^t$ is a finite nonnegative combination of characters $k\mapsto e(k\cdot y)$. Summing one character against $\nu$ gives $G(y)\ge0$. Shifting its argument multiplies this term by a complex number of modulus one, proving (3).

**Lower estimate.** If $|I|\ge D$, then
$$
                        Z_I(1)>6M(I)/5 .                             \tag{4}
$$
Include each position of $I$ independently with probability $1/2$. Only the empty choice can contribute more than $2^{-D}$ to the value of $G$ at the subset sum. Consequently
$$
   \sum_k\nu(k)\operatorname{Re}\psi_I(k)\le 2^{1-D},
   \qquad
   \psi_I(k)=\prod_{j\in I}\frac{1+e(k\cdot x_j)}2 .
$$
Every frequency in $M(I)$ has $\operatorname{Re}\psi_I(k)\ge1/\sqrt2$, since each subset sum of the scalar phases stays within $1/8$ of zero. The sum of the absolute values weighted by $\nu$ is at least $\sqrt2 M(I)-2^{1-D}$. Use $2^{1-D}\le\alpha/32$ and
$$
            |\psi_I(k)|=\prod_{j\in I}\sqrt{1-w_j(k)}
                           \le \rho_I(k)
$$
to obtain (4).

## 3. Parameters and the first operation

We start with $I=\{0,\ldots,v-1\}$ and only delete positions, stopping when $|I|<D$. A run is a maximal interval of consecutive members. A trim of size $H$ replaces $I$ by
$$
                 I^\circ=\{j:j,j+1,\ldots,j+H\in I\}.
$$
Thus a trim removes at most $H$ positions per run and never splits a run.

Here are the parameters used throughout.
$$
 \begin{aligned}
       R&=4d\lceil\log_2(8Bd)\rceil,&
       m&=\lceil d^{1/4}\rceil,&
       \epsilon&=(100b^2 m R v)^{-1},\\
       \delta&=(400dB v^2)^{-1},&
       K&=d\lceil\log_2(2/\delta)\rceil,&
       L&=\lceil16b^2\log((2b+3)v)\rceil,\\
       E_*&=32\log(100L).
 \end{aligned}
$$
Take the least positive integer $H$ with
$$
     v2^{-H}\le 1/(8R),\qquad
     2^{-H}\le\epsilon/(2mR),\qquad
     2v2^{-H}+2Bd\delta\le1/(100v).
$$
In particular $H=O_{b,r}(\log(2v))$. Write $t_j(k)=\|k\cdot x_j\|$. We will repeatedly use
$$
         w_j(k)\ge4t_j(k)^2,\qquad t_{j+1}(k)\le b t_j(k).
$$

**First operation.** Whenever possible, choose a $k\in\mathcal B$ with
$$
              E_{I^\circ}(k)\le E_*,
                 \qquad \sum_{j\in I} t_j(k)>1/8.                    \tag{5}
$$
There are two cases.

**Case A.** At some $j\in I$ we have $\epsilon\le t_j(k)< 1/(2m)$. Trim once, delete the remaining positions where $t_j(k)\ge1/(2b)$, and trim again. At most $b^2 E_*$ individual deletions are required between trims. On every remaining run before the last trim the centered representatives $z_j$ of $k\cdot x_j$ obey $z_{j+1}=a_jz_j$ over the reals. Hence each position surviving the last trim has $t_j(k)\le 2^{-H}$.

**Case B.** No such $j$ exists. Keep exactly
$$
                   J=\{j\in I:t_j(k)<\epsilon\}.
$$
Smallness persists along each run. If $j\in J$ and $j+1\in I$, then $t_{j+1}(k)\le b\epsilon<1/(2m)$, so the failure of Case A forces $j+1\in J$. This has two consequences. First, each run loses only an initial segment. Second, filtering commutes with trimming,
$$
                         J^\circ=J\cap I^\circ.
$$
Each position in $I^\circ\setminus J^\circ$ has $t_j(k)\ge1/(2m)$ and so costs at least $1/m^2$ in energy. Thus $|I^\circ|-|J^\circ|\le m^2 E_*$. This counts the cost on the trimmed set directly, including when entire short runs disappear.

Each case leaves $\sum_{j\text{ surviving}} t_j(k)\le1/(8R)$. This is immediate in Case B from $v\epsilon\le1/(8R)$. Both cases delete at least one position.

**Counting these operations.** There are fewer than $R$ applications of (5), even with arbitrary other deletions in between. Otherwise the first $R$ chosen frequencies have distinct subset sums. In an equality of subset sums, the last vector on which they differ would be a signed sum of earlier ones, violating (5) by the triangle inequality on the then current $I$. This gives $2^R\le(2RB+1)^d$, whereas the reverse strict inequality follows from $R=4du$ with $u=\lceil\log_2(8Bd)\rceil$ and $2RB+1\le u2^u+1<2^{4u}$.

Moreover the number $n_A$ of Case A operations is $O_r(d)$. Among their frequencies no nontrivial relation with integer coefficients of magnitude at most $m$ is possible. At the witness position for the last vector with nonzero coefficient, its multiple has distance at least $\epsilon$ because its distance before multiplication was less than $1/(2m)$. The earlier terms contribute at most $mR2^{-H}\le\epsilon/2$ there. Thus all sums with coefficients $0,\ldots,m$ are distinct and
$$
                       (m+1)^{n_A}\le(2mRB+1)^d.
$$
Taking logarithms proves the estimate, including $d=1$ by adjusting the constant.

## 4. When no frequency satisfies (5)

At such a step put $M=M(I)$. For $U=I$ and $U=I^\circ$, take the largest positive integer $t_U$ satisfying
$$
                          Z_U(t_U)\ge6M/5 .                         \tag{6}
$$
Both definitions use the same $M$. In either case the total $\nu$-mass of frequencies with $E_U\le E_*$ is at most $M$ by failure of (5). Thus
$$
         Z_U(D)\le M+\exp(-D E_*/2)\le M+2^{-D}<6M/5.
$$
Estimate (4) and monotonicity now give
$$
                1\le t=t_I\le t'=t_{I^\circ}<D .
$$
At either chosen exponent the weight $\nu(k)\rho_U(k)^{t_U}$ on frequencies with $E_U(k)>E_*$ totals **at least $M/5$**.

If $t'\ge4t$, perform just a trim. Otherwise delete one position as specified in Sections 5 and 6.

### The number of steps consisting only of a trim

Compare successive steps consisting only of a trim, ignoring all other steps in between. Write $I,J$ for their inputs, $t,q$ for their first exponents, and $M=M(I)$. Since $J\subseteq I^\circ$, we claim
$$
                         M(J)q\ge 2Mt .                             \tag{7}
$$
If $q\ge2t$, this is immediate. Otherwise $q+1\le2t$, so $t'-(q+1)\ge2t$. Each frequency with $E_{I^\circ}>E_*$ satisfies $\rho_{I^\circ}<1/16$. Using the $M/5$ mass bound at $t'$ and maximality at $J$ gives
$$
          6M(J)/5>Z_J(q+1)\ge Z_{I^\circ}(q+1)
                       \ge 16^{2t} M/5.
$$
Since $16^{2t}\ge12t$ and $q\ge1$, this proves (7).

The quantity $M(I)t$ doubles between successive such steps and lies between $\alpha$ and $D$. There are therefore $O_r(d)$ trims of this kind.

## 5. Locating a single deletion

Here (5) fails and $t'<4t$. Put $C=I^\circ$. We will choose a position to delete from $I$. The essential point is that one probability distribution works for many possible sets of positions at once.

For $A\subseteq\{0,\ldots,v-1\}$ write
$$
                   N_H(A)=\{j:|j-a|\le H\text{ for some }a\in A\}
$$
within the original set of positions. Call $A$ adequate for $C$ if $|A|\le KL$ and there are $L$ subsets $A_i\subseteq A\cap C$ with the following properties.

- The sets $W_i=\bigcup_{a\in A_i}\{a,\ldots,a+H\}$ are pairwise disjoint between different $i$. They lie in $I$ by definition of $C$.
- For each $j\in C\setminus N_H(A)$ and each $i$, the point $x_j$ is within $\delta$ in torus sup distance of some sum $\sum_{a\in A_i}\sigma_a x_a$, $\sigma_a\in\{-1,0,1\}$.

Section 6 will supply such sets. Take a random $k$ from
$$
                k\in\mathcal B,\qquad E_I(k)>E_*
$$
with weights $\nu(k)\rho_I(k)^t$. Then choose $j\in I$ with conditional probabilities $w_j(k)/E_I(k)$.

**Claim.** For every adequate $A$,
$$
                      \Pr(j\in N_H(A))\ge 1/1024.                   \tag{8}
$$

Fix $A$ and associated sets $A_i$. Put $\gamma=1/512$. We bound the weight of those $k$ for which
$$
                   E_{I\cap N_H(A)}(k)\le \gamma E_I(k).             \tag{9}
$$
Write $Y=E_I(k)>E_*$. By disjointness some $i$ has $E_{W_i}(k)\le Y/L$. Take the first such $i$. Write $z_j(k)\in[-1/2,1/2)$ for the centered representative of $k\cdot x_j$. On the edges
$$
          j\in\bigcup_{a\in A_i}\{a,\ldots,a+H-1\}
$$
form the **integer carries** $c_j(k)=a_j z_j(k)-z_{j+1}(k)$. Use each edge once. A nonzero carry requires $|z_j(k)|\ge1/(2b)$ and hence $w_j(k)\ge1/b^2$. Each carry has magnitude at most $b$.

The record consists of $i$ and the set $F$ of pairs $(j,c_j(k))$ with nonzero carry on these edges. In particular $|F|\le b^2Y/L$. Assign the record a weight
$$
       p(i,F)=\exp(-E_*/8)\exp(-a|F|),\qquad a=2\log((2b+3)v).
$$
As $L\ge8b^2a$, we have $p(i,F)\ge e^{-Y/4}$. There are at most $v(2b+1)$ possible pairs. Even summing over all subsets of this universe gives
$$
        \sum_{i,F} p(i,F)
           \le L e^{-E_*/8}(1+e^{-a})^{v(2b+1)}
           \le 2L e^{-E_*/8}\le 1/12 .                              \tag{10}
$$
Indeed $v(2b+1)e^{-a}\le1/2$ and $e^{-E_*/8}=(100L)^{-4}$.

Within each nonempty class of frequencies satisfying (9) and having the same record, take $k_0$ minimizing $E_I$. For any $k$ in the class the differences of their centered representatives on each recorded interval are multiplied by $a_j$ without any additive term. Here the record also determines the zero carries since the layer determines all its edges. The difference of the representatives at the end has magnitude at most one. Working back $H$ steps from that end proves
$$
            \|(k-k_0)\cdot x_u\|\le 2^{-H}\qquad(u\in A_i).
$$
For $j\in C\setminus N_H(A)$ apply the signed approximation from adequacy and $\|k-k_0\|_1\le2Bd$ in the ordinary vector norm. Counting up to $v$ terms in each of two subset sums gives
$$
                 \|(k-k_0)\cdot x_j\|\le 2v2^{-H}+2Bd\delta
                       \le 1/(100v).
$$
On $C\cap N_H(A)$ we use $w_j(k-k_0)\le8(w_j(k)+w_j(k_0))$, which follows from the triangle inequality and $4\|y\|^2\le\sin^2(\pi y)\le16\|y\|^2$. Using (9) and $E_I(k_0)\le Y$ gives
$$
                 E_C(k-k_0)\le \frac{16}{10^4 v}+16\gamma Y
                         \le Y/16.                                  \tag{11}
$$

We can now charge the whole class to its record. In fact
$$
        \rho_I(k)^t\le e^{-tY/2}
               \le e^{-Y/4}\rho_C(k-k_0)^{4t}
               \le p(i,F)\rho_C(k-k_0)^{4t},
$$
by (11), the lower exponential bound on $\rho_C$ and $t\ge1$. After multiplication by $\nu(k)$ and summation, the shift inequality (3) bounds the weight of this class by
$$
                     p(i,F)Z_C(4t)<p(i,F)\,6M/5,
$$
where $t'<4t$ was used. By (10) the total exceptional weight is at most $M/10$. The original weight was at least $M/5$. Thus with probability at least $1/2$ the conditional chance of choosing a position in $N_H(A)$ exceeds $\gamma$. This proves (8).

## 6. A single set for all the nested inputs

The sets $C=I^\circ$ at the one-position steps are nested, even when other operations intervene. We need two facts. First, for **any** such nested list there exists an $A$ adequate for the entire list. Second, we can use this fact to choose the deletions without any knowledge of the future.

### Construction after a nested list is given

Order positions by last appearance in $C$, latest first. Omit positions never present and break ties arbitrarily. Every $C$ is an initial segment of this order.

Scan the positions and keep a position when adding its point to the kept list leaves all subset sums pairwise at sup distance greater than $\delta$. This selects at most $K$ points, since their distinct subset sums are separated and there are at most $\lceil1/\delta\rceil^d$ boxes of side at most $\delta$ in a partition of the torus. If a point is skipped, two subset sums would be within $\delta$ of each other. Exactly one uses the new point, so it is within $\delta$ of a signed sum of earlier kept points.

Repeat for $L$ layers, each time ignoring all positions at distance at most $H$ from any previously kept position in a **previous layer**. Use the same order throughout. Let $A$ be the union of the kept positions. For any $C$ take $A_i$ to be the positions kept in layer $i$ that belong to $C$. The sets $W_i$ are disjoint across layers. Any $j\in C\setminus N_H(A)$ was considered and skipped in every layer. Its approximations use only earlier positions in that layer, all belonging to $C$. This proves adequacy simultaneously.

### Choosing deletions in forward order

Give every subset $A$ of at most $KL$ positions initial weight one. At each one-position step discard candidates inadequate for the current $C$. Choose $j\in I$ maximizing the total remaining weight of candidates with $j\in N_H(A)$. Delete $j$ from $I$ and halve the weight of every candidate hit in this way. This rule is finite and uses only data already available.

By (8) the maximizing $j$ hits at least a $1/1024$ fraction of the remaining weight, by averaging against the one distribution there. Thus each such step reduces total weight by a factor at most $1-1/2048$, counting also the candidates just discarded. The initial total is at most $(v+1)^{KL}$ by listing positions with padding.

For the nested inputs actually encountered, the construction above supplies at least one candidate never discarded. All deleted positions are distinct. Its weight can therefore be halved at most $|N_H(A)|\le(2H+1)KL$ times. If $n_1$ positions have been removed by these steps, we get
$$
          2^{-(2H+1)KL}\le(v+1)^{KL}(1-1/2048)^{n_1}.
$$
In particular
$$
               n_1\ll KL\big(H+\log(2v)\big)
                      \ll_{b,r} d\log^3(2v).                        \tag{12}
$$
The argument applies to each finite initial part of the process. It also shows that the candidates cannot all have been discarded at any step.

## 7. Counting every deleted position

We summarize the rule so the priority of the cases is unambiguous.

| Condition | Operation |
|---|---|
| Some $k$ satisfies (5) | Use Case A or B of Section 3 for that $k$ |
| Otherwise, $t'\ge4t$ | Trim once |
| Otherwise | Delete the single position specified in Section 6 |

Each step strictly reduces the size of $I$ whenever $|I|\ge D$. Here is a finite count that works before passing to asymptotics.

Let $e(I)=|\{j\in I:j+1\notin I\}|$ be the number of runs. The quantity we pay for at each step is the decrease of $|I^\circ|$. Initially $v\le H+|I^\circ|$, and at termination $|I^\circ|<D$. Three elementary facts give the cost.

1. Trimming cannot increase $e(I)$ and reduces $|I^\circ|$ by at most $H e(I)$. In fact every right endpoint after trimming, shifted by $H$, is an original right endpoint.
2. Erasing one position creates at most one new right endpoint and removes at most $H+1$ members of $I^\circ$. Only windows containing the erased position are affected.
3. Case B creates no right endpoints and costs at most $m^2 E_*$, by Section 3.

Let $T$ bound the number of Case A steps, $U\ge b^2 E_*$ be an integer and $N$ bound the number of single-position steps from (12). The run count at each intermediate stage is at most $Q_*=1+N+(T+1)U$. There are at most $2D+1$ trims outside Case A by (7), since $2^{-D}\le M(I)t\le D$. Consequently
$$
\begin{aligned}
v\le H+D &+ Rm^2 U + T\big(2H Q_*+(H+1)U\big)\\
          &+(2D+1)H Q_*+N(H+1).
\end{aligned}
$$
The first term on the right after $H+D$ pays for all Case B steps. The second pays for two trims and up to $U$ erasures at every Case A step. The last two terms pay for the regular steps.

Taking $u=\log(2v)$ gives $T=O_r(d)$, $U=O_{b,r}(u)$, $Q_*=O_{b,r}(du^3)$, $H=O_{b,r}(u)$ and $v\ll_{b,r}d^2u^4$. To remove $v$ from the logarithm, first use $\log^4(2v)\ll v^{1/2}$ to get $v\ll_{b,r}d^4$. Substitution gives (1).

### An explicit version checked in Lean

Here are constants for (1). They are large and have been chosen to make the verification simple. Put
$$
   A_0=16 b^2 r^4(h+6),\qquad
   c_0=\max(12,1+\lceil\log_{16}A_0\rceil),\qquad
   C(b,r)=10^{14}16^{2c_0}c_0^4 .
$$
Then there is a strict return among the first
$$
                       C(b,r)d^2(1+\lfloor\log_{16}d\rfloor)^4
$$
positions. This is [`near_quadratic`](TwoPrimeWindows/ReturnTheorem.lean). The theorem [`mixed_digits`](TwoPrimeWindows/ReturnTheorem.lean) writes the return as multiplication of the starting vector by
$$
                       \sum_{j\in J}\prod_{\ell<j}a_\ell
$$
for one nonempty $J$. Ordinary real coordinates suffice since every computation is invariant under integral changes of the starting lifts.

For the verification, take any integer $s\ge12$ with $X=2^s$ and $b^2B\le X^4$. Use the same $D,B$ as before. The following alternative choices satisfy the inequalities in the proof.
$$
\begin{aligned}
    v&=10^{14}X^8s^4, & H&=128s, & \delta&=X^{-64}, & \epsilon&=X^{-32},\\
    m&=X, & R&=16sd, & T&=16d, & K&=64sd,\\
    U&=L=256b^2s,& E_*&=256s,& a&=32s .
\end{aligned}
$$
For example, $v<X^{16}$, $2RB+1<X^{16}$ and $2TmB+1<X^{16}$, which give the two strict packing bounds. In (10) one can use $\exp(1)\ge2$. Take $N=2048((16s+2H+1)64sdL+1)$ in (12). It is at most $10^{10}X^4s^3$, and $Q_*\le 11\cdot10^9 X^4s^3$. Substituting into the Section 7 inequality gives a right hand side strictly less than $v$. Thus the no-return assumption is impossible. Now $s=c_0+\lfloor\log_{16}d\rfloor$ satisfies the required conditions and gives the stated upper bound.

## 8. Cost at cuts

### The finite exponent

For the [three versions](RETURNS.md#real-coordinates-and-test-moduli) of the extreme-digit problem, the theorem gives
$$
   \boxed{\displaystyle
     \frac{\sqrt v}{\log^2(2v)}\ll_s D_s(v)\le G_s(v)\le E_s(v)\ll_s\sqrt v.}
$$
Indeed apply (1) to any real coordinates detecting the $0,1$ words at radius $1/s$, with $b=r=s$. For grid multipliers one uses $x_{0,i}=(s-1)u_i/s^v$. A strict return misses the entire closed target, hence also the half-open target. The upper bound is the [tree construction](TREE.md#1-a-tree-of-positive-sums). In particular
$$
                  \lim_{v\to\infty}\frac{\log E_s(v)}{\log v}=\frac12,
$$
and likewise for $D_s,G_s$. The proof identifies the exponent, leaving the logarithmic gap.

### The surplus exponent

Let $s=p^a\ge3$ be a prime power. Take a recognizing set with a sequence of [cuts](CUTS.md) $P_0<P_1<\cdots$, and write $e_j$ for the number of tests in $(P_{j-1},P_j]$ outside the chain $P_j,P_j/s,\ldots$. Then
$$
   \operatorname{ord}_p P_n\ll n+\sum_{j=1}^n e_j^2\log^4(2+e_j),
    \qquad
    N(P_n)\ll n\left(n+\sum_{j=1}^n e_j^2\log^4(2+e_j)\right).      \tag{13}
$$
Constants here may depend on the schedule, the cuts and the base. In fact, if $v$ is the largest integer with $P_{j-1}s^v\mid P_j$, the [cut obstruction](RETURNS.md#consequences-for-cost-at-cuts) gives $E_s(v)\le e_j$ for all sufficiently late blocks with $v>0$. Apply (1) directly to the $e_j$ coordinates. The increase in the valuation is less than $a(v+1)$. This proves the first bound in (13). There are at most $1+\lfloor\operatorname{ord}_p P_n/a\rfloor$ main-chain tests in each block up to $P_n$, proving the second.

Two consequences follow.

**A square-root law under a weaker hypothesis.** If $\sum_{j\le n}e_j^2\log^4(2+e_j)=O(n)$, then $N(P_n)=O(n^2)$ and
$$
                   N(X)-\log_s X=\Omega(\sqrt{\log X}).
$$
The [square-root schedule](CUTS.md#4-a-construction-attaining-the-rate) attains this order.

**A cube-root exponent under a first moment bound.** If $\sum_{j\le n}e_j=O(n)$, then $N(P_n)=O(n^3\log^4(2n))$ since $\sum e_j^2\le(\sum e_j)^2$. Hence
$$
       \boxed{\displaystyle
              N(X)-\log_s X=\Omega\left(
                \frac{(\log X)^{1/3}}{(\log\log X)^{4/3}}\right).}      \tag{14}
$$
The [tree construction](TREE.md#5-cost-at-every-scale) satisfies this same first moment bound and achieves surplus $\Theta_s((\log X)^{1/3})$. In particular no exponent below $1/3$ works in this class.

For both deductions, $P_n\ge2^n$ and the polynomial bound on $N(P_n)$ imply reciprocal summability by grouping tests in blocks. At $P_n\le X<P_{n+1}$, the [cut inequality](CUTS.md#1-what-happens-at-a-cut) now gives
$$
          N(X)-\log_s X\ge n\log_s\!\frac{s}{s-1}-O(1),
          \qquad \log_s X\le N(P_{n+1})+O(1).
$$
Inverting the preceding polynomial estimates proves both assertions. For (14) one may assume $n\le\log X$, since the other case already gives more.

### What has been formalized

Lean checks (1) with the [explicit constant](#an-explicit-version-checked-in-lean) and the resulting length bound for any detector using real coordinates. The asymptotic deductions for the three minima and the block estimates in Section 8 have written proofs.

| Part of the argument | Lean file |
|---|---|
| Characters and the scalar trigonometric estimates | [ReturnWave](TwoPrimeWindows/ReturnWave.lean) |
| Nonnegative combinations of characters and the shift inequality (3) | [ReturnKernel](TwoPrimeWindows/ReturnKernel.lean), `Kernel.centered` |
| The mean over the power set, (4) and the score hypotheses | [ReturnMean](TwoPrimeWindows/ReturnMean.lean), `Kernel.start` and `Kernel.regular` |
| Binomial coefficients, complete grid and short average | [ReturnTrig](TwoPrimeWindows/ReturnTrig.lean) and [ReturnAverage](TwoPrimeWindows/ReturnAverage.lean) |
| Decay and the product polynomial in (2) | [ReturnTail](TwoPrimeWindows/ReturnTail.lean) and [ReturnTensor](TwoPrimeWindows/ReturnTensor.lean), `Trig.positive_kernel` |
| The two sparse operations and the two counting bounds | [ReturnPacking](TwoPrimeWindows/ReturnPacking.lean) and [ReturnSparse](TwoPrimeWindows/ReturnSparse.lean) |
| Score comparison, threshold exponent and doubling at a trim | [ReturnSpectrum](TwoPrimeWindows/ReturnSpectrum.lean) and [ReturnExponent](TwoPrimeWindows/ReturnExponent.lean) |
| Total weight in (10) and the condition on the number of nonzero entries | [ReturnRecords](TwoPrimeWindows/ReturnRecords.lean) |
| Comparison to a minimum-energy member, class bound and the probability estimate from the records | [ReturnClasses](TwoPrimeWindows/ReturnClasses.lean) and [ReturnProbability](TwoPrimeWindows/ReturnProbability.lean) |
| Scalar projections, expansion and amplification on equal carry sequences | [ReturnPhase](TwoPrimeWindows/ReturnPhase.lean) and [ReturnCarry](TwoPrimeWindows/ReturnCarry.lean) |
| Recording the nonzero carries and comparing two modes as in (11) | [ReturnEdges](TwoPrimeWindows/ReturnEdges.lean) and [ReturnComparison](TwoPrimeWindows/ReturnComparison.lean) |
| Choosing a layer, producing the records and applying (8) | [ReturnSelection](TwoPrimeWindows/ReturnSelection.lean), `adequate_code`, `orbit_hits` and `advance_orbit` |
| Averaging, halving and the numerical cap | [ReturnGame](TwoPrimeWindows/ReturnGame.lean) |
| One selection working throughout a nested family and disjoint layers | [ReturnLayers](TwoPrimeWindows/ReturnLayers.lean) |
| The forward rule and the invariant at every prefix | [ReturnHistory](TwoPrimeWindows/ReturnHistory.lean) |
| Separation of the subset sums in the torus and the combined bound | [ReturnTorus](TwoPrimeWindows/ReturnTorus.lean) |
| Trimming and the count of right endpoints | [ReturnEnds](TwoPrimeWindows/ReturnEnds.lean) |
| The explicit scale, the numerical hypotheses and the bound on the total cost | [ReturnScale](TwoPrimeWindows/ReturnScale.lean), [ReturnCalibration](TwoPrimeWindows/ReturnCalibration.lean) and [ReturnCost](TwoPrimeWindows/ReturnCost.lean) |
| Simultaneous returns, mixed radix, restricted digits and the length bound for detectors | [ReturnTheorem](TwoPrimeWindows/ReturnTheorem.lean), `near_quadratic`, `mixed_digits`, `binary_digits` and `detector_bound` |
| The two regular operations and the complete finite bound | [ReturnCounters](TwoPrimeWindows/ReturnCounters.lean) and [ReturnBudget](TwoPrimeWindows/ReturnBudget.lean), `Budget.finite` and `Budget.find_return` |

In the namespace `TwoPrimeWindows.Returns`, `History.advance` chooses the next deletion assuming a common distribution on the currently available positions. It makes no assumption on the future history. The theorem `torus_history_bound` gives the following precise version of (12). Take $1\le 2^u\delta$ and $v+1\le 2^t$. Then
$$
                   n_1<2048\big((t+2H+1)duL+1\big).
$$
The torus approximation in the source is a difference of two subset sums, which is the same as a signed sum after cancelling the intersection.

The [two-sided Lean theorem](TwoPrimeWindows/TreeLower.lean) is for the constructed schedule. The [formal cut inequality](TwoPrimeWindows/CostCuts.lean) supplies one input to the application. The unrestricted surplus and the logarithmic gaps in (1) and (14) remain open here.
