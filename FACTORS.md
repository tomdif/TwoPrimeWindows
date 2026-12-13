# Correction before the divisors are known

[Ordinary completion](COMPLETION.md) · [Uniform counting](DENSITY.md) · [Lean statement](TwoPrimeWindows/FactorPrefixes.lean) · [Exact checks](checks/factors.txt)

**Sharp dependence on the multiplier bound.** With $d=1,\ r=3$ the worst simultaneous cost is $35b^2/48+O(1)$ for the full interval of multipliers. The additional cost over one specified length is $b^2/16+b/3+O(1)$. The [one-circle proof](SCALAR.md) gives the finite bounds and a formula for every finite set of multipliers. It also [characterizes the intermediate points](SCALAR.md#3-from-characters-to-modular-factors) of (5) in all dimensions.

## 1. Split every multiplication independently

Fix integers $d\ge1$, $b,r\ge2$. Take any $x_0\in\mathbb T^d$ and multipliers $2\le a_j\le b$, with $x_{j+1}=a_j x_j$. Write $V_n=\{0,\ldots,n-1\}$, $S_y(A)=\sum_{j\in A}y_j$ and $|z|_{\mathbb T}=\max_i\|z_i\|$.

**Theorem.** There exists a single finite set $P\subset\mathbb N$, with
$$
                          |P|=O_{b,r}(d^2\log^4(2d)),
$$
that works in the following order.

1. Choose any factorization $a_j=u_j v_j$ into positive integers at every position. Take $y_j=u_j x_j$. Both endpoints of each step are allowed.
2. Choose any length $n$, any target $C\subseteq V_n$ and any prescribed exterior word $A\subseteq V_n\setminus P$.
3. There is $B\subseteq V_n\cap P$ with
$$
                |S_y(A)+S_y(B)-S_y(C)|_{\mathbb T}<1/r .             \tag{1}
$$

The starting point and the original multipliers are given *before* selecting $P$. Neither the divisors nor the length need be known. The indices remain labelled even if several $y_j$ coincide. The target is an attainable sum on the chosen list. Taking $u_j=1$ includes the [quadratic lower examples](COMPLETION.md#1-universal-completion).

**Example on a two-prime grid.** For $a_j=2p$ with $p$ an odd prime, one may take an arbitrary corner
$$
                y_j=2^{j+e_j}p^{j+f_j}x_0,\qquad e_j,f_j\in\{0,1\}
$$
of each successive diagonal square. The same correction indices work for all the choices. More generally one may use all divisors of a product of prime powers, with the corresponding finite box of exponents at each step.

### Why the order matters

Double twice from $1/5$. In units of fifths the two positions can take values $1$ or $2$, and $2$ or $4$, respectively. Once the choices are known, keep a position equal to $2$ if available. It covers the circle, and an earlier unselected singleton has distance $1/5$. If there is no $2$, keep either position. The other has distance $1/5$.

In contrast, a preselected first position fails on the list $(1,2)$ for target $3$ and empty exterior. A preselected second position fails on $(2,4)$ for target $2$ and empty exterior. All four errors have distance $2/5$. So both positions are needed. The [exhaustive calculation](scripts/check_factors.py) finds a strict increase on 1,512 of 7,920 small labelled orbits when both optimizations require all prefixes.

The factor condition also matters. If the adversary can choose arbitrary multipliers up to three on the orbit starting at $1/3$ under doubling, it can multiply by three on every selected index and by one elsewhere. All selected points vanish. Even one unselected point is then an impossible target at strict radius $1/3$.

## 2. A stronger estimate

For an integer frequency $k$ put
$$
  t_j(k)=\|k\cdot x_j\|,\qquad T_U(k)=\sum_{j\in U}t_j(k).
$$
The proof only requires the following bounds on the chosen list, for every $k,j$.
$$
       \|k\cdot y_j\|\le b\,t_j(k),\qquad
       t_{j+1}(k)\le b\,\|k\cdot y_j\| .                              \tag{2}
$$
These follow by multiplication by $u_j$ and $v_j$, respectively.

There is a free subset $J\subseteq P\cap V_n$ depending on the length, still chosen before the list $y$. Write $U=V_n\setminus P$ and $D=(\lceil\log_2(4r)\rceil+6)d$. For *every* list satisfying (2), every shift $z$ satisfying
$$
                   \|k\cdot z\|\le b T_U(k)\quad\text{for all }k,     \tag{3}
$$
and every $C_J\subseteq J$, more than a $2^{-D}$ fraction of $B_J\subseteq J$ satisfy
$$
                |z+S_y(B_J)-S_y(C_J)|_{\mathbb T}<1/r .             \tag{4}
$$
In particular (3) allows arbitrary integer coefficients in $[-b,b]$ on the original exterior points $x_j$. For (1), take $z=S_y(A)-S_y(C\cap U)$, use (2) and cancel common terms. Copy $C$ at the selected positions outside $J$ and use (4) for the rest.

## 3. Comparing two ends of a step

Use the same positive kernel as in [the length theorem](QUADRATIC.md#2-a-finite-positive-fourier-kernel), with coefficients $\nu(k)$. Recall that the ordinary signal at $y_j$ is $w_j^y=\sin^2(\pi k\cdot y_j)$. Put
$$
  m=(2b+1)^2,\qquad \beta=b(2b+1),\qquad
  w'_j=\frac{\sin^2(\pi k\cdot x_{j+1})}{m}.
$$
Use $E'_I=\sum_{j\in I}w'_j$, $\rho'_I=\prod_{j\in I}(1-w'_j/2)$, and $Z'_I=\sum_k\nu(k)\rho'_I$. Measure the favorable mass instead at the beginning of each step,
$$
                      M'_I=\sum_{bT_I(k)\le1/8}\nu(k).
$$
For every admissible list and $J\subseteq I$,
$$
                  Z^y_J\le Z'_J,\qquad M^y_J\ge M'_I .               \tag{5}
$$
Indeed $4\|t\|^2\le\sin^2(\pi t)\le16\|t\|^2$, so the second half of (2) gives $w'_j\le w_j^y$. The first half gives the mass comparison. Both new quantities can be computed from the original orbit alone.

The [shift inequality](QUADRATIC.md#2-a-finite-positive-fourier-kernel) still holds for this signal. Each damping factor is a convex combination of the old factor at $x_{j+1}$ and the constant one. In particular it is still a positive combination of characters.

## 4. Getting a small score on every prefix

Here are the changes to [the common deletion argument](COMPLETION.md#7-one-finite-set-for-every-prefix). The parameters are those of the uniform count with multiplier bound $\beta$. Work up to a fixed horizon $N$. As before $I^\circ$ denotes the positions with $H$ more consecutive available steps and $e(I)$ counts the runs of $I$.

* **Capture and records.** Use the ordinary orbit $x_{j+1}$ for the common captured positions $W$. For a record of $d$ coordinate values costing $a$ per letter, the alternative threshold is $8mad$ in ordinary energy. The capture bound accommodates this and twice the ordinary deletion cost. A nonzero carry on this shifted orbit costs at least $1/(mb^2)=1/\beta^2$ in the new energy. The number of layers therefore pays for the records. Multiplying both the energy threshold and the charge per letter by $m$ in the [label construction](TwoPrimeWindows/ReturnLocalized.lean) preserves the relative energy comparison. Dividing by $m$ before charging the labels restores the original price bound.
* **Sparse step.** If $E'_{I^\circ}(k)\le E_*$ but $bT_I(k)>1/8$, use the original phases at $x_j$ to find a peak. The run bound gives the peak even with the factor $b$. In $I^\circ$ discard the first index of each run to obtain $L$. Each $j\in L$ has $j-1\in I^\circ$, so the ordinary energy on $L$ is at most $mE_*$. There are at most $e(I)$ extra losses and no new runs. On $L$, erasing phases at least $1/(2b)$ costs at most $\beta^2 E_*$, just as allowed by the larger parameter. In the persistent case the cost is bounded on $L$ by the old packing estimate at the enlarged scale. The retained frequencies are packed using $x_j$ in both cases.
* **Regular step.** If no such sparse mode exists, the total weight of the modes of small new energy on $I^\circ$ is at most $M'_I$. The [level argument](QUADRATIC.md#4-when-no-frequency-satisfies-5) uses just this condition and monotonicity of the mass. Apply it to $Z'$ and $M'$. The one-position operation uses the records at $x_{j+1}$.

If $R$ is the bound on sparse steps, $T$ the smaller bound on steps with a moderate phase, and $e_*$ the run bound, the extra charge is at most $R e_*$. The explicit parameters satisfy $R\le TH$, so it fits in a second copy of the existing budget. Free truncation to shorter prefixes is unchanged.

Consequently the simultaneous argument gives a common exception set $G$ of size at most $4F_0$, where $F_0$ is the [uniform loss](DENSITY.md#an-explicit-bound-checked-in-lean) at $\beta$. For each $n\le N$ some $I\subseteq V_n$ contains $V_n\setminus G$, with $I^\circ$ containing $V_{\max(n-H,0)}\setminus G$, and
$$
                                  Z'_I<6M'_I/5 .                     \tag{6}
$$

## 5. Passing to the actual list

Apply the [paired layers](COMPLETION.md#7-one-finite-set-for-every-prefix) to $x_{j+1}$ with $2\beta^2D+1$ usable layers. Let $P_0$ be the union of $G$ and the chosen neighborhoods. Put
$$
 J=I\cap P_0,\qquad P=P_0\cup(P_0+1)\cup\{0\}.
$$
If $E'_J(k)<2D$, the ordinary energy on $J$ for the shifted orbit is less than $2mD$. The layer count exceeds the resulting bound on nonzero carries. Hence, exactly as in [the readout estimate](COMPLETION.md#3-spending-more-layers-once),
$$
       b\sum_{j\in V_n\setminus P_0} t_{j+1}(k)\le1/1000,\qquad
       E'_{I\setminus J}(k)\le1/32.
$$
Every $j\in V_n\setminus P$ has $j-1\in V_n\setminus P_0$, so the first bound implies $bT_U(k)\le1/1000$. This is the reason for retaining the immediate successors and zero.

By the [score comparison](COMPLETION.md#3-spending-more-layers-once), (5) and (6),
$$
    Z^y_J \le Z'_J\le(32/31)Z'_I+2^{-D}
              \le (5/4)M^y_J+2^{-D}.
$$
Every mode with total variation on the *actual* $J$ at most $1/8$ has $E'_J\le E^y_J\le1<2D$. Condition (3) therefore bounds its shift by $1/1000$. The [shifted Fourier estimate](COMPLETION.md#4-choose-the-exterior-word-last) proves (4) with $J$ in both roles.

The explicit bound is $8(32^4+1)\,\mathrm{returnLength}(\beta,r,d)+1$. The [finite restriction argument](COMPLETION.md#7-one-finite-set-for-every-prefix) passes to one set on the entire infinite orbit. The estimate stays uniform in all choices of intermediate points.

## Verification guide

| Step | Lean source |
|---|---|
| The two inequalities (5) and the shift inequality | [FactorSpectrum](TwoPrimeWindows/FactorSpectrum.lean) |
| The record comparison | [FactorRecords](TwoPrimeWindows/FactorRecords.lean) |
| Losing at most the first point per run | [FactorChop](TwoPrimeWindows/FactorChop.lean) |
| The two operations and the common budget | [FactorWork](TwoPrimeWindows/FactorWork.lean), [ReturnBudget](TwoPrimeWindows/ReturnBudget.lean) and [ReturnTrace](TwoPrimeWindows/ReturnTrace.lean) |
| Score transfer and selection | [FactorControl](TwoPrimeWindows/FactorControl.lean) and [FactorSelection](TwoPrimeWindows/FactorSelection.lean) |
| Numerical inequalities | [FactorScale](TwoPrimeWindows/FactorScale.lean) |
| Full theorem | [FactorPrefixes](TwoPrimeWindows/FactorPrefixes.lean), `Factor.prefix_controls`, `Factor.prefix_completion` and `Factor.divisor_completion` |

Both (1) and (4) are formalized. The small examples use exact integer computations.
