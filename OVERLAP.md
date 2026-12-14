# How often does the overlap change?

[Construction and sharpness](REGISTERS.md) · [Exact calculator](scripts/registers.py) · [Independent checks](scripts/check_registers.py) · [Report](checks/registers.txt)

On a four-by-four torus the four equality tests in the [digit cycle](REGISTERS.md#3-building-a-largest-example) have expected overlap one. Under independent uniform translations the actual overlap is zero, one or two with respective probabilities $1/8,3/4,1/8$. Every proper subfamily has exactly its expected overlap at every translation.

On $t$ clocks of length four the same construction hides a dependence among $2t$ patterns. The chance of seeing it in one random experiment is exactly $2^{-t}$. We compute the full distribution for every alphabet and then prove an optimal query bound for the binary case.

## 1. The overlap law

Let $m\ge2$ be any integer. Take clocks of orders $m^{e_i}$, with $d\ge1$ clocks in total and $t\ge1$ of the exponents at least two. Read the low digit of every clock, followed by the second digit when present. Require each digit to equal the next on this cycle. Translate each equality test by its own independent uniform group element. Put

$$
b=m^{\sum_i e_i-d-t},\qquad K=\frac{\text{number of simultaneous solutions}}{b}.
$$

The denominator counts the unused digits. Define

$$
L_j=\left(1-\frac{j(j-1)}{m^2}\right)^t
\quad(1\le j\le m),\qquad L_{m+1}=0.
$$

**Theorem.** The variable $K$ takes values in $\{0,\ldots,m\}$ with

$$
\Pr(K=h)=\frac{L_h-L_{h+1}}{h}\quad (1\le h\le m),
\qquad
\Pr(K=0)=\sum_{j=2}^{m}\frac{L_j}{j(j-1)}.
$$

In particular,

$$
\mathbb E K=1,\qquad \operatorname{Var}(K)=\sum_{j=2}^m L_j,\qquad
\boxed{\Pr(K\ne1)=(1-2/m^2)^t.}
$$

For $m=3,t=2$ the four probabilities, starting at zero, are $26/81,32/81,20/81,3/81$. The law depends only on the alphabet and the number of clocks contributing a second digit. The formula also holds at $t=0$ for a uniform rotation, as produced by a cycle of at least two single-digit clocks. The *sharp* single-digit construction in [Section 3](REGISTERS.md#3-building-a-largest-example) uses one more test and has a different law.

```sh
python3 -B scripts/registers.py law 3 2
python3 -B scripts/registers.py law 4 3
python3 -B scripts/registers.py threshold 2 3 1 --law
```

The first two commands give normalized counts. The last command gives actual counts, including unused digits.

## 2. From carries to fixed points

At a clock with two digits $x,y$, denote the two local shifts on the internal and outgoing edges by $(a,a')$ and $(b_0,b')$ respectively. The outgoing edge shifts the next low digit by $e$. All equations in this section are modulo $m$. The two equalities read

$$
y+a'+[x+a\ge m]=x+a,\qquad
x_{\rm next}+e=y+b'+[x+b_0\ge m].
$$

Eliminate $y$. The next low digit is determined by the map

$$
x\longmapsto x+c+[x\ge m-b_0]-[x\ge m-a],
\qquad c=a-a'+b'-e.
$$

The two cuts are independent and uniform in $\{1,\ldots,m\}$. The rotation $c$ is independent of both cuts and uniform, even with one clock where $e=b_0$, since $a'$ is fresh. A single-digit clock contributes a rotation. Different clocks use different edge shifts. The normalized count $K$ is exactly the number of fixed points of the composite map, since a starting low digit determines all the other used digits.

## 3. A finite chain for the gaps

Lift each map periodically to the integers, adding $m$ to the image when the input increases by $m$. The lift is nondecreasing, with successive increments in $\{0,1,2\}$. Distinct points can merge but never reverse cyclic order.

Fix $2\le k\le m$. Start at a distinguished point of an ordered $k$-tuple of distinct points and record its clockwise gaps $x_1,\ldots,x_k$, all positive with sum $m$. Each cut lands in gap $i$ with probability $x_i/m$, counting the right endpoint. A split changes the vector to $x+e_i-e_j$ with weight $x_i x_j/m^2$, summed over ordered choices $i,j$. Discard a path when a gap becomes zero, since merged points cannot both be fixed. Denote the resulting substochastic matrix on positive compositions by $P_k$.

Conditional on the gap history without collisions, the last distinguished point is uniform because the final map includes a fresh rotation. Rotations between steps preserve gaps. Thus the probability of fixing every point of a given tuple is its gap return probability divided by $m$. For each gap vector there are $m(k-1)!$ ordered tuples, counting the starting position and the cyclic order of the other labels. Summing and dividing by $k!$ gives

$$
\mathbb E\binom Kk=\frac{1}{k}\operatorname{tr}(P_k^t).
$$

A single point has return probability $1/m$, so $\mathbb E K=1$.

## 4. Trace of the chain killed at a collision

The unrestricted chain is the neutral Moran resampling chain. For the polynomial method on the full simplex see [Corujo, Lemma 3.7](https://alea.impa.br/articles/v20/20-18.pdf#page=21). We need the operator with the boundary removed. The following argument includes the multiplicities on that space.

Use $x_1,\ldots,x_{k-1}$ as variables and set $x_k=m-\sum_{i<k}x_i$. Every function on the positive compositions has a unique polynomial representative of the form

$$
x_1\cdots x_k\, q(x_1,\ldots,x_{k-1}),\qquad \deg q\le m-k.
$$

Indeed the product is nonzero in the interior. After subtracting one from every coordinate we have the nonnegative simplex of total $m-k$. The products of binomial polynomials in the first $k-1$ shifted coordinates, of total degree at most $m-k$, give a triangular evaluation matrix with ones on the diagonal, ordered by total degree.

Set $e_k=0$ on these first $k-1$ variables. On the representatives the operator acts by

$$
P f=f+m^{-2}\sum_{i,j=1}^k x_i x_j\big(f(x+e_i-e_j)-f(x)\big).
$$

It preserves divisibility by every $x_i$, since on the corresponding face all terms changing that coordinate have weight zero and all the others vanish. This polynomial identity holds on the whole affine face. The factors are pairwise relatively prime. The product factor therefore remains, and its vanishing at the boundary implements killing.

The first derivative terms cancel in pairs. The sum of second derivative terms, before division by $m^2$, is

$$
m\sum_{i<k}x_i\partial_{ii} f
-\sum_{i,j<k}x_i x_j\partial_{ij} f.
$$

The first part lowers total degree, as do all higher Taylor terms. The second part acts on the top homogeneous degree $j$ by $-j(j-1)$. Thus the degree filtration is preserved. For $k\le j\le m$, the diagonal scalar $1-j(j-1)/m^2$ occurs once for every monomial of degree $j-k$ in $k-1$ variables. This gives

$$
\mathbb E\binom Kk=\frac{1}{k}\sum_{j=k}^m\binom{j-2}{k-2}L_j.
$$

Writing $F(z)=\mathbb E z^K$, expand around one and use the binomial theorem to obtain

$$
F'(z)=1+(z-1)\sum_{j=2}^m L_j z^{j-2}.
$$

Comparing coefficients gives all positive masses. Subtract their sum from one to obtain the mass at zero. Evaluating the first two derivatives at one gives the stated moments.

## 5. What a binary overlap experiment can learn

Here is a precise observation model. Let $m=2$, $t\ge1$, and suppose the patterns themselves are hidden. The two possibilities are

* independent digit tests, one per used digit, each requiring that digit to be zero, or
* the equality cycle with unknown fixed initial translations of the rows.

A query specifies a translation for each row and returns overlap counts, even for all subfamilies if desired. The first family has full normalized count one for every query, by triangular recovery of the digits. The proper counts of the two families always agree.

On two points a split map is a rotation if the cuts agree, and constant otherwise. A composite with a constant map has one fixed point. A composite of rotations has zero or two. The cuts agree at a split exactly when the two low shifts at that clock agree after adding the unknown translations. Thus each query tests a single mask of $t$ bits, the differences of the requested low shifts on the internal and outgoing edges. Every mask can be requested. The joint count differs from one exactly on the unknown mask.

**Exact query bounds.** Write $M=2^t$. Deterministic adaptive discrimination with no errors takes exactly $M$ queries in the worst case. With $0\le q\le M$ queries the best worst-case probability of witnessing a deviation under the alternative is $q/M$. If a guess is allowed on either side, the smallest worst-case error is

$$
\frac{M-q}{2M-q}.
$$

To prove the bounds, follow the history of answers given by the independent family. A deterministic strategy can test at most $q$ different masks on that history. Any other mask reproduces the entire history. For randomized strategies, fix the randomness first and average over uniform hidden masks. This bounds detection by $q/M$, attained by testing $q$ distinct masks chosen uniformly. For two-sided error let $\alpha$ be the probability of guessing the cycle on the independent history. On histories guessing independence, the average miss probability is at least $1-q/M$. Thus worst-case error is at least $\max(\alpha,(1-\alpha)(1-q/M))$. Uniform sampling followed by the balancing coin attains equality.

This lower bound concerns access through overlaps. Given the actual rows, the [Fourier algorithm](REGISTERS.md#4-reproducing-the-result) reads much more information.

## 6. Scope of the checks

The [Lean theorem](TwoPrimeWindows/RegisterExact.lean) proves the sharp size and existence at prescribed fractions for prime bases. The distribution and query bounds above are written proofs. The [test script](scripts/check_registers.py) compares direct translations, counts of composite maps and powers of the gap matrices against the formulas. It also checks the binary masks and tests arbitrary integer rows by direct summation. See the [complete report](checks/registers.txt).
