# A uniform proportion of simultaneous returns

[Near-quadratic length](QUADRATIC.md) · [Matching obstruction](TREE.md) · [Marked positions](MARKERS.md)

**Stronger conclusion.** [Universal completion](COMPLETION.md) shows that every word can be changed on a fixed set of positions to reach any attainable target within the same tolerance. It gives a probability bound even for correlated digits under a uniform lower bound on the probabilities of both values conditional on all other digits.

## 1. The result

Take $b,r\ge2$, $d\ge1$ and any finite orbit on the $d$-torus
$$
            x_0,\ldots,x_{v-1},\qquad x_{j+1}=a_j x_j,\quad
            a_j\in\{2,\ldots,b\}.
$$
There is no restriction on the initial point. Choose a subset $A$ of the positions uniformly from all $2^v$ possibilities, including the empty set.

**Theorem.** For some constant depending only on $b,r$,
$$
 \boxed{\displaystyle
 \Pr\left(\max_i\left\|\sum_{j\in A} x_{j,i}\right\|<1/r\right)
        \ \ge\ 2^{-C_{b,r}d^2\log^4(2d)}.}                           \tag{1}
$$
The bound is independent of $v$. In particular it gives exponentially many choices of $A$ in long orbits. To count only nonempty choices, multiply the right side by $2^v$ and subtract one.

For example, take $x_j=s^j y$ with any real vector $y$. In the first $v$ digit positions, a fixed positive fraction of all base-$s$ words with digits $0,1$ multiply $y$ into the open box about zero. The fraction can depend on the dimension, the base and the box but is uniform in $y$ and in the number of digits.

**The power of the dimension is best possible.** Fix $b=r=s\ge3$. The [tree construction](QUADRATIC.md#1-statement) gives arbitrarily large $d$ and rational orbits of length $w\gg_s d^2$ with only the empty return. The starting coordinates have denominators dividing $s^w$. Every later point is zero. The proportion of returns is exactly $2^{-w}$ for every $v\ge w$, however large. Thus no bound of the form $2^{-o(d^2)}$ can hold uniformly.

### Why the length theorem does not suffice

A single returning set in every short interval gives a collection of individual returns. Their unions may leave the prescribed box. Instead, we condition some of the digits to be zero and track the *probability* of a return in the remaining random word. We show that a bounded number of such conditions makes this probability appreciable.

The main issue is that the [finite proof](QUADRATIC.md) uses $\log(2v)$ in several places. Here $v$ can be arbitrarily large at fixed $d$. The first new ingredient replaces the universe of positions in the selection argument by a set of polynomial size in $d$. It works before the deletions have been chosen.

## 2. Capturing low-energy frequencies

We use the notation and the finite polynomial of [Section 2 of the length proof](QUADRATIC.md#2-a-finite-positive-fourier-kernel). Let $V=\{0,\ldots,v-1\}$, $\mathcal B=[-B,B]^d\cap\mathbb Z^d$ and
$$
 \begin{aligned}
  t_j(k)&=\|k\cdot x_j\|, &
  w_j(k)&=\sin^2(\pi k\cdot x_j), &
  E_U(k)&=\sum_{j\in U}w_j(k).
 \end{aligned}
$$
In particular $4t_j^2\le w_j\le16t_j^2$. Throughout the proof $d$ can be assumed sufficiently large depending on $b,r$. For smaller dimensions pad every point by zeros and increase the constant in (1).

Put
$$
         Y=d^5,\qquad \tau=d^{-8},\qquad \eta=d^{-12},
         \qquad P=d^{40},\quad R=4d\lceil\log_2(8Bd)\rceil.
$$
We will use a set $W\subseteq V$ with $|W|\le d^{31}$ such that
$$
     k\in\mathcal B,\quad E_V(k)\le Y
       \quad\Longrightarrow\quad
     \max_{j\in V\setminus W}t_j(k)\le \tau,\quad
     E_{V\setminus W}(k)\le1/256.                                   \tag{2}
$$
The maximum condition is vacuous on the empty set.

**Construction.** Start with $W$ empty. If a frequency of energy at most $Y$ has $t_j(k)>\tau$ at a position outside $W$, add *all* its positions with $t_j(k)>\eta$ to $W$. This adds at most $Y/(4\eta^2)$ positions. There are fewer than $R$ rounds. Indeed the selected frequency vectors have distinct subset sums up to that point. In a collision take the last vector with a nonzero coefficient in the difference and use its witness position. All earlier vectors have distance at most $\eta$ there, and $R\eta<\tau$. Now $2^R>(2RB+1)^d$ as in the [frequency packing argument](QUADRATIC.md#3-parameters-and-the-first-operation). This proves termination, the size bound, and the first part of (2).

**Summing the small phases.** Extend the orbit by one step if necessary. At every position
$$
                    2t_j\le t_{j+1}+b^2w_j.
$$
If $2bt_j<1$, expansion gives $2t_j\le t_{j+1}$. Otherwise $b^2w_j\ge1\ge2t_j$. Summation and cancellation give
$$
               \sum_{j\in V}t_j(k)\le1+b^2 E_V(k).
$$
Consequently $E_{V\setminus W}(k)\le16\tau(1+b^2Y)\le1/256$ for the frequencies under consideration. This is the assertion where pointwise smallness alone, with no bound on $v$, would be inadequate.

## 3. Conditional probability and sparse operations

Use the parameters of [Section 3 of the length proof](QUADRATIC.md#3-parameters-and-the-first-operation) with $P$ in place of $v$ in the **parameter formulas only**. In particular $H,L=O_{b,r}(\log(2d))$, $K=O_r(d\log(2d))$ and $\epsilon=(100b^2mRP)^{-1}$. Keep the actual index set $V$ and its original order. We use $I$ for the positions still available, $C=I^\circ$ for their trim and $e(I)$ for the run count.

Write $p(I)$ for the probability of a return when all digits outside $I$ are set to zero. Then
$$
               p(I)\le 2^{|V\setminus I|}p(V),\qquad
               p(I)\ge 2^{-|I|}.                                    \tag{3}
$$
The first bound is conditioning on an event of probability $2^{-|V\setminus I|}$ and the second counts the all-zero word.

We run the deletion rule while $p(I)\le2^{-D}$, starting at $I=V$. In this regime $|I|\ge D$ by (3). For the moment only start steps with $|V\setminus I|\le d^3$. At each such step
$$
                    e(I)\le1+d^3,\qquad
                    |V\setminus C|\le d^3+H(1+d^3).
$$
We will prove a stronger bound on the number of deletions, including the last step.

**Starting the score.** For the original nonnegative kernel $G$ bounded by one, the expectation over random subsets of $I$ satisfies
$$
              \mathbb E\,G\left(\sum_{j\in A}x_j\right)
                     \le p(I)+2^{-D}\le2^{1-D}.
$$
This is exactly the bound used for (4) in the length proof. All score and level inequalities are unchanged.

**Sparse operations.** For a low-energy mode satisfying (5) of that proof we have $\sum_{j\in I}t_j(k)>1/8$. Some $j\in I$ must satisfy
$$
                             t_j(k)>2R\epsilon .
$$
Otherwise $2bt_j<1$ everywhere on $I$. Within each remaining run $2t_j\le t_{j+1}$ up to the last position. Summing backwards shows that the variation on the run is at most $4R\epsilon$, and $4R\epsilon e(I)\le1/8$, a contradiction.

Perform Case A or B as before. In both cases every surviving phase of the selected mode has distance at most $\epsilon$. In Case A use $2^{-H}\le\epsilon$. In Case B the displayed witness guarantees a strict deletion. In the binary packing argument use the witness again. Even all earlier terms together have distance at most $R\epsilon$ there. The packing with digits $0,\ldots,m$ in Case A is unchanged. Thus there are still fewer than $R$ sparse operations, with $O_r(d)$ of type A. The only use of the size of $I$ in the earlier variation estimate has been removed.

## 4. Keeping the record count independent of length

In a regular step we still compare the scores on $I$ and $C$, with no change to the actual sets. Trim-only steps still satisfy (7) of the length proof. For a single-position step use the same probability distribution on $I$ as in [Section 5](QUADRATIC.md#5-locating-a-single-deletion), and make just two changes.

### Restrict the candidates

Use candidates $A\subseteq W$ of size at most $KL$, requiring adequacy for $C\cap W$. Thus the layers $A_i$ belong to $A\cap C\cap W$, and the approximations need only cover
$$
                       (C\cap W)\setminus N_H(A).
$$
The forward intervals of the layers lie in $I$, even if some of their positions lie outside $W$. They are disjoint across layers as before. In particular a layer with edge energy at most $E_I(k)/L$ always exists.

### Give very high energies separate records

Put $a=2\log((2b+3)P)$ and use the original record prices $e^{-E_*/8}e^{-a|F'|}$. Use disjoint alphabets for the two cases.

1. If $E_I(k)\ge8ad$, record the whole frequency as the $d$ pairs $(i,k_i)$, with a fixed layer index. The price covers the required weight since $8a|F'|\le E_I(k)$. No two different frequencies have the same record.
2. If $E_I(k)<8ad$, then $E_V(k)\le8ad+d^3\le Y$. Use the usual layer index and nonzero carries. Each nonzero carry has $t_j(k)\ge1/(2b)>\tau$, hence is at a position in $W$. The original price estimate applies.

The total alphabet has size at most $d(2B+1)+|W|(2b+1)\le P(2b+1)$. Thus (10) of the length proof still gives a total price at most $1/12$. The layer labels distinguish the zero carries exactly as before.

### Check the comparison within a class

For a pair of equal records take $k_0$ of least energy on $I$ in the class and write $Z=E_I(k)>E_*$. The full-frequency case has $k=k_0$. Otherwise (2) applies to both. For the exceptional modes in (9) of the length proof, split $C$ into three pieces.

- On $(C\cap W)\setminus N_H(A)$, the equal-carry calculation gives distance at most $2P2^{-H}+2Bd\delta\le1/(100P)$ for the difference frequency. The number of terms in each approximating sum is bounded by $|W|\le P$. The total energy here is at most $16/(10^4P)\le1/16$.
- On $(C\cap W)\cap N_H(A)$, the bound $w_j(k-k_0)\le8(w_j(k)+w_j(k_0))$ gives energy at most $16Z/512$.
- On $C\setminus W$ the same pointwise inequality and (2) give at most $16/256=1/16$.

The combined energy is at most $1/8+Z/32\le Z/16$. This is (11), so the class comparison and the $1/1024$ hitting probability go through. The choices of the next index still use only the current and past inputs.

## 5. Stopping and counting

The sets $C\cap W$ in the single-position steps are nested. Apply [Section 6](QUADRATIC.md#6-a-single-set-for-all-the-nested-inputs) with universe $W$. The initial candidate weight is at most $(P+1)^{KL}$ and the final surviving candidate loses at most $(2H+1)KL$ halvings. The actual single deletions need not be inside $W$. They are distinct positions, which is all that is needed for the bound on halvings. Thus at every prefix their count is
$$
                         O_{b,r}(d\log^3(2d)).
$$
The number of runs is at most this order as well, including immediately after a step.

By the [accounting in Section 7](QUADRATIC.md#7-counting-every-deleted-position), the decrease of the trimmed cardinality in any such prefix is at most $C'_{b,r}d^2\log^4(2d)$. For clarity, a prefix need not end at a small remaining set. The **actual** number of deleted positions satisfies
$$
              |V|-|I|\le H+\big(|V^\circ|-|I^\circ|\big)
$$
because the original $V$ is an interval and $I^\circ\subseteq I$. Therefore the same order bounds all deletions, including the last step taken from within the provisional cap. For sufficiently large $d$ this is less than $d^3$, proving by induction that the cap can never stop the process.

Every step strictly reduces $|I|$. Since $p(\varnothing)=1$, the process must reach an input with $p(I)>2^{-D}$. Now (3) gives
$$
           p(V)\ge2^{-|V\setminus I|}p(I)>
                  2^{-D-|V\setminus I|},
$$
which proves (1).

## 6. Independent digits with unequal probabilities

The same order holds if position $j$ is chosen independently with probability $p_j\in[\lambda,1-\lambda]$, for fixed $0<\lambda\le1/2$. Constants may now also depend on $\lambda$.

Here are the changes. Put $\beta=4\lambda(1-\lambda)$ and replace the signal everywhere by $w_j=\beta\sin^2(\pi k\cdot x_j)$. Then
$$
      |1-p_j+p_j e^{2\pi i t}|^2
             =1-4p_j(1-p_j)\sin^2(\pi t)
             \le 1-\beta\sin^2(\pi t).
$$
The same damping factor $1-w_j/2$ dominates the modulus and is a nonnegative combination of characters. The lower estimate for a good frequency uses only that *each* subset gives a real part at least $1/\sqrt2$. The difference bound $w_j(k-k_0)\le8(w_j(k)+w_j(k_0))$ still holds. Each count based on the lower bound $w_j\ge4\beta t_j^2$ costs an extra factor $1/\beta$. In particular take $L\ge8ab^2/\beta$, use $U\ge b^2E_*/\beta$ in the run count, and use $1+b^2Y/\beta$ for the full variation bound. The size of $W$ remains at most $d^{31}$ for all sufficiently large $d$.

The conditional probability inequality becomes $p(I)\le\lambda^{-|V\setminus I|}p(V)$. There is no need for $|I|\ge D$ once the expectation estimate in Section 3 holds. Run the same proof until $p(I)>2^{-D}$ and absorb $\log_2(1/\lambda)$ into the final constant.

## An explicit bound checked in Lean

Write $h=\lceil\log_2(4r)\rceil$ and $D=(h+6)d$. Using the [same constant as in the length theorem](QUADRATIC.md#an-explicit-version-checked-in-lean), take
$$
              F=32^4 C(b,r)d^2(1+\lfloor\log_{16}d\rfloor)^4 .
$$
For all $v\ge0$, let $R(I)$ count the subsets of $I$ returning to the open box, and put $V=\{0,\ldots,v-1\}$. Lean proves the following bounds.
$$
 \begin{aligned}
    &\exists I\subseteq V,\qquad
       |V\setminus I|+D\le F,\qquad 2^{|I|}<2^D R(I),\\
    &2^v<2^F R(V).
 \end{aligned}
$$
This gives the unconditional probability bound $2^{-F}$ for the uniform distribution. The first line is stronger in another direction. **After fixing at most $F-D$ digits to zero, the exponent is linear in the dimension.** The positions to fix may depend on the orbit. On the examples with only the empty return at length $w$, any such $I$ has $|I|<D$, so one must fix at least $w-D+1$ positions. Thus the quadratic power of $d$ is necessary for conditioning too.

The second line gives at least $2^m$ distinct *nonempty* returning subsets as soon as $v\ge F+m$, by integrality and strict inequality.

### Verification guide

| Step | Lean source |
|---|---|
| Count successful words in the kernel estimate | [ReturnMean](TwoPrimeWindows/ReturnMean.lean), `Kernel.upper_mean_count` |
| Sum variation over intervals and construct the bounded set | [ReturnCapture](TwoPrimeWindows/ReturnCapture.lean), `Orbit.total_variation` and `Orbit.capture` |
| Compare records and locate single deletions | [ReturnLocalized](TwoPrimeWindows/ReturnLocalized.lean), `Captured.compare` and `Captured.hits` |
| Bound the number of actual deletions and condition on zeros | [ReturnBudget](TwoPrimeWindows/ReturnBudget.lean), `Budget.State.deletions`, `Budget.condition` and `Budget.proportion` |
| Apply the selection argument and verify parameters | [ReturnCapacity](TwoPrimeWindows/ReturnCapacity.lean) and [ReturnWide](TwoPrimeWindows/ReturnWide.lean) |
| Uniform bounds for all lengths and mixed radix weights | [ReturnDensity](TwoPrimeWindows/ReturnDensity.lean), `conditional_proportion`, `uniform_proportion`, `many_returns`, `mixed_proportion` and `binary_proportion` |

The formal proof uses larger constants than the asymptotic proof above. With $X=2^s$ from the [explicit length argument](QUADRATIC.md#an-explicit-version-checked-in-lean), use the parameters for $32s$, except that the digit count parameter stays at $X$. Take $Y=X^{22}$, $\eta=X^{-50}$ and $\tau=X^{-32}$. The constant in the bound for the number of deletions grows by at most $32^4$. The unequal-probability extension in Section 6 has a written proof.
