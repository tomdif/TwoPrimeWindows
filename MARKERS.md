# One marked digit and the cost of a fixed denominator

[Lean theorem](TwoPrimeWindows/MarkedOne.lean) · [How to build the tests](#3-constructing-the-tests) · [Integer checks](checks/marked.txt) · [Simultaneous returns](QUADRATIC.md)

## 1. A factor of two

Fix an integer $s\ge3$. Write the numbers $1\le k<s^{2h+1}$ in base $s$, padding with zeros. Impose just one restriction. The middle digit cannot be $s-1$.

Choose real numbers $y_1,\ldots,y_d$ such that for every allowed $k$,
$$
                         \max_i \|k y_i\|\ge 1/s ,
$$
where $\|x\|$ is distance to the nearest integer. How small can $d$ be?

| Allowed coordinates | Minimum number |
|---|---:|
| Multiples of $1/s^{2h+1}$ | exactly $2h+1$ |
| Multiples of $1/s^{2h+2}$ | $h+O_s(\log(2+h))$ |
| Arbitrary real numbers | $h+O_s(\log(2+h))$ |

**One extra digit of denominator precision can halve the dimension asymptotically.** The two grid problems use the same inputs and the same closed interval. There is no change of endpoint convention. The real lower bound is $h+1$.

For example, in base three at length $2049$, the original grid needs $2049$ coordinates. The [explicit construction](scripts/check_marked.py) on the next grid uses $1045$, within $20$ of the real lower bound. This count is obtained by building the list. Its validity for all the inputs follows from the proof.

### The grid obstruction

Here is a direct proof of the exact answer on the original grid. Write $n=s^{2h+1}$. Consider the points in the $d$-torus indexed by
$$
        k=a+s^{h+1}c,\qquad
        0\le a<(s-1)s^h,\quad 0\le c<s^h .
$$
Two distinct indices give a nonzero difference modulo $n$. Choose its sign to make the difference in $a$ nonnegative. If necessary add $n$ to make the difference in $c$ nonnegative modulo $s^h$. The result is an allowed number. Adding $n$ is legitimate here because $n y_i$ is an integer for every $i$. Thus the points are pairwise at sup distance at least $1/s$. The $s^d$ half-open boxes of side $1/s$ can each contain at most one point. We obtain
$$
                     s^d\ge (s-1)s^{2h}>s^{2h}.
$$
Conversely, the $2h+1$ numbers $s^{-1},\ldots,s^{-(2h+1)}$ suffice even for all nonzero $k$. The lowest nonzero digit gives a hit.

On the larger grid the same argument no longer permits addition of $n$. Instead we can regard the input as having a new leading zero. This supplies a second marked position and puts the entire input within $h$ places below some mark. Section 3 exploits this observation.

## 2. Arbitrary positions

Let $v\ge1$, number positions from zero at the units place and let $M\subseteq\{0,\ldots,v-1\}$. The admissible positive integers $k<s^v$ satisfy
$$
                k\bmod s^{p+1} < (s-1)s^p\qquad(p\in M).
$$
Unmarked digits are free. Denote the three minima by

- $d_R$, for real coordinates and the closed target $[1/s,1-1/s]$,
- $d_C$, for multiples of $1/s^v$ and the same closed target,
- $d_P$, for multiples of $1/s^v$ and the half-open target $[1/s,1-1/s)$.

Membership refers to the fractional part of $k y_i$. Thus $d_R\le d_C\le d_P$. When $s=3$ and all positions are marked, these are the three [restricted-digit minima](RETURNS.md#real-coordinates-and-test-moduli). The change from digits $0,1$ to $0,2$ in the original grid problem is invertible modulo $3^v$.

Let $F=1+\max M$ for nonempty $M$ and $F=0$ otherwise. Write

- $J=v-F$ for the length of the unrestricted top part,
- $G$ for the maximum number of consecutive unmarked positions in $0,\ldots,F-1$, with zero allowed,
- $H=\max(G,J)$ for the longest unrestricted run anywhere.

**Theorem.** Uniformly in the choice of marks,
$$
\begin{aligned}
 H &\le d_R \le H+O_s(\sqrt v),\\
 G+J &\le d_C \le d_P \le G+J+O_s(\sqrt v),\\
 \sqrt v/\log^2(2v) &\ll_s d_R .
\end{aligned}
$$
For $M\ne\varnothing$ the first two lower bounds improve to $\max(G+1,J)$ and $G+1+J$. The real upper bound uses multiples of $1/s^{v+1}$. The $O_s(\sqrt v)$ errors can also be replaced by $O_s(1+|M|+\log(2v))$.

In particular, if $H+1=v^{\theta+o(1)}$ along a family, all three dimensions are $v^{\max(\theta,1/2)+o(1)}$. When $H/\sqrt v\to\infty$ the leading terms displayed in the theorem are sharp. At small $H$ a logarithmic gap remains.

### Lower bounds

Each free run of length $H$ starting at $i$ gives the $s^H$ indices $a s^i$, $0\le a<s^H$. Every positive difference is admissible, so the same box argument gives $H\le d_R$, with no periodicity needed. For an inner run of length $G$ ending just below a mark, allow $0\le a<(s-1)s^G$ instead. This gives $G+1\le d_R$. With the original denominator one may combine this run with the free top part by taking
$$
             a s^i+c s^F,\qquad
             0\le a<(s-1)s^G,\quad 0\le c<s^J .
$$
Exactly the sign choice and wrap used in Section 1 give $G+1+J\le d_C$. If there are no marks, $d_R=d_C=v$ follows directly.

Finally every nonzero word with digits $0,1$ is admissible. By [the simultaneous return theorem](TwoPrimeWindows/ReturnTheorem.lean), any real detector with $d$ coordinates satisfies $v<C(s,s)d^2(1+\lfloor\log_{16}d\rfloor)^4$. Apply this with $d=d_R\le v$.

## 3. Constructing the tests

Fix a grid denominator $n$. We test a phase $x$ with $nx\in\mathbb Z$ by looking at $\{ux\}$ for integer multipliers $u$, using the half-open target. A miss implies $\|ux\|\le1/s$.

### A short list for an unrestricted phase

For any integer $L\ge0$ a list with at most
$$
     c_s(L)=L+\lceil\log_2\max(1,L)\rceil+2(1+\lceil\log_2 s^2\rceil)
$$
multipliers forces $\|x\|<s^{-L}$ if every test misses. In particular the entire nonzero grid of order $s^v$ can be detected by $c_s(v)$ probes. This counts **all** probes. The [extra-multiplier problem](TREE.md) requires a specified set of $v$ powers to be included, a different constraint.

**Start.** For $L\le2$ use $\pm2^i$ for $0\le i\le\lceil\log_2 s^2\rceil$. Both signs missing forces strict distance below $1/s$. Each doubling of a surviving phase doubles its distance, since a number of absolute value less than $2/s$ cannot have distance less than $1/s$ by crossing to the other end of the interval. This gives the required accuracy. Negative probes can be taken modulo $n$.

**Lift.** Suppose a list guarantees accuracy $s^{-m}$. For $1\le d\le m$, put
$$
     S=1+s+\cdots+s^{d-1},\qquad R=S+1.
$$
Multiply all probes in the old list by $R$ and add $1,s,\ldots,s^{d-1}$. We claim the new accuracy is at least $m+d-1$ digits.

Write $x$ in $[0,1)$. If every probe misses, $\|Rx\|<s^{-m}$. The $d$ new misses give
$$
          s^d x=(s-1)u+z,\qquad
          u\in\mathbb Z,\quad 0\le u\le S,\quad 0\le z\le1 .
$$
Indeed at each step the next radix digit is $0$ or $s-1$, with a remainder of one allowed at an endpoint. Thus
$$
          R x = u+\frac{(s-2)u+Rz}{s^d},
          \qquad 0\le(s-2)u+Rz\le s^d.
$$
The numerator is at distance less than one from an end of $[0,s^d]$. At the lower end this forces $u=0$, and at the upper end $u=S$ since the deficit is $(s-2)(S-u)+R(1-z)$. It follows that either $Rx<s^{-m}$ or $R(1-x)<s^{-m}$. Since $R\ge s^{d-1}$ this proves the claim.

For $L>2$, recursively choose $m=1+\lceil (L-1)/2\rceil$ and $d=L-m+1$. Each step costs one probe more than the number of digits gained. The depth is at most $\lceil\log_2 L\rceil$. Equivalently, as in Lean, any $L\le2^u+1$ can be reached with at most $L+u$ probes plus the fixed starting cost, by taking the previous capacity $2^{u-1}+1$ whenever it is needed. This proves the bound. The proof uses the same [radix lifting identity](TwoPrimeWindows/RadixBlock.lean) that propagates integer representatives in the schedule problem.

### A single sum for many marks

First work on $n=s^v$. Choose an integer $t\ge1$ and divide the positions below $F$ into successive groups of length $t$, allowing a shorter last group. From each group containing a mark select the highest mark. Let $m$ be the number selected, so
$$
              m\le\min(|M|,\lceil F/t\rceil).
$$
For every $i<F$ there is a selected $p$ with $i\le p<i+G+t$. Start with the first mark at or above $i$ and then move to the highest mark in its group.

For each selected $p$ take the multiplier $w_p=s^{v-1-p}$. The phase it produces is
$$
                   x_p=\{w_p k/n\}=(k\bmod s^{p+1})/s^{p+1}.
$$
Admissibility ensures $x_p<1-1/s$, so a miss forces $x_p<1/s$. Starting with multiplier $R=0$, also test the successive sums $R\leftarrow R+(s-2)w_p$ in any order. Whenever the previous sum phase and $x_p$ are both below $1/s$, their combination is strictly below $1-1/s$. It does not wrap. Missing the sum test forces the new phase below $1/s$ again, and that phase dominates both inputs. This is the [positive-sum construction](TREE.md#1-a-tree-of-positive-sums) with arbitrary leaves. At most $2m$ probes were used.

Apply the short list with $L=G+t$ to the final sum phase. Since it is below $1/s$, a complete miss implies $x_p<s^{-(G+t)}$ for every selected $p$. If the lowest nonzero digit were at $i<F$, a selected $p$ above it would give $x_p\ge s^{-(p+1-i)}\ge s^{-(G+t)}$. Thus $s^F$ divides $k$.

Apply a separate short list with $L=J$ to $k/n$. The surviving phase is a multiple of $s^{-J}$ and strictly closer to zero than $s^{-J}$. Only $k=0$ remains. We have proved
$$
                 d_P\le 2m+c_s(G+t)+c_s(J).
$$

For real tests, use the grid of denominator $s^{v+1}$ and insert the mark $v$. This always permits the original input, whose leading digit there is zero. The new inner gap is $H$ and there is no free tail. The second short list can be omitted, giving
$$
                 d_R\le2\min(|M|+1,\lceil(v+1)/t\rceil)+c_s(H+t).
$$
Take $t=\lfloor\sqrt{v+1}\rfloor+1$ for the square-root error or $t=1$ for the bound in terms of the number of marks.

## 4. Verification

The finite inequalities above are formalized for arbitrary integers $s\ge3$. The Lean upper bounds allow a harmless extra $c_s(0)$ in the lifted construction. The asymptotic statements follow by direct substitution.

| Result | Lean source |
|---|---|
| Admissibility, digit shift and lowest nonzero digit | [MarkedDigits](TwoPrimeWindows/MarkedDigits.lean) |
| Selecting marks, combining the tests and the elementary bound $(2+\lceil\log_2s\rceil)(H+\lfloor\sqrt v\rfloor+1)$ | [MarkedUpper](TwoPrimeWindows/MarkedUpper.lean) |
| Real box bound and the simultaneous-return obstruction | [MarkedLower](TwoPrimeWindows/MarkedLower.lean) |
| Lifting one block and the uniform list | [MarkedCompression](TwoPrimeWindows/MarkedCompression.lean) and [MarkedUniform](TwoPrimeWindows/MarkedUniform.lean) |
| The two lists and the leading zero | [MarkedLeading](TwoPrimeWindows/MarkedLeading.lean) |
| Periodic packing | [MarkedPacking](TwoPrimeWindows/MarkedPacking.lean), `two_intervals` |
| Exact cost on the original closed grid and the real bounds with one mark | [MarkedOne](TwoPrimeWindows/MarkedOne.lean), `one_grid` and `one_real` |

The [independent construction](scripts/check_marked.py) computes all residues with integers. It checks every choice of marks in 532 layouts, including the empty and full sets, for 2,411,164 word checks with both denominators and up to three choices of $t$. A further 3,792,600 phase checks cover the short-list lemma, including non-power denominators. See the [recorded report](checks/marked.txt).
