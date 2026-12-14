# Proof guide

Read [How many tests force an integer?](output/pdf/Two_Prime_Windows.pdf) for definitions, proofs and references. The [main argument](OPTIMAL_SAMPLING.md) can also be read on GitHub. This is a research note. A written proof, a finite calculation and a Lean theorem provide different kinds of evidence.

**Several clocks.** The [sharp size for prime-power clocks](REGISTERS.md) is proved in [RegisterExact](TwoPrimeWindows/RegisterExact.lean), including the constructions at all prescribed fractions with denominator $p$. The [verification map](REGISTERS.md#5-verification-map) traces the proof from character compression to cyclic digit tests with carries. The [distribution of overlaps and the optimal binary query bound](OVERLAP.md) have written proofs. [Independent checks](scripts/check_registers.py) compare direct enumeration, compositions of maps and gap matrices.

**Arbitrary periodic words.** [Small witnesses and sharp periods](WORDS.md) extend the shift question to words with gaps. Lean proves the [two-per-prime bound](TwoPrimeWindows/WordBound.lean) for integer words and the [sharper binary bound](TwoPrimeWindows/WordBinary.lean) at all odd or cube-free periods. The remaining even upper bound, the sharp examples and the full five-word distribution have written proofs. [Direct shifts, autocorrelations and phase counts](scripts/check_words.py) check the [order calculator](scripts/words.py).

**Translated windows.** [The cycle criterion and inverse problem](PHASES.md) classify which periodic blocks have constant joint counts under all translations, and which fractions admit a first failure on the full family. Lean proves [the cycle criterion](TwoPrimeWindows/WindowGraph.lean), [the exact inverse theorem](TwoPrimeWindows/WindowInverse.lean) and [the count range](TwoPrimeWindows/WindowCounts.lean). The complexity reduction has a written proof. The [calculator](scripts/phases.py) handles fixed blocks and prescribed fractions.

**Partial recovery.** [The sharp circle inequality and products of savings](PARTIAL.md) show how little information suffices to improve the count. See [ArcConcentration](TwoPrimeWindows/ArcConcentration.lean), [ArcPolygon](TwoPrimeWindows/ArcPolygon.lean), [CostGainBound](TwoPrimeWindows/CostGainBound.lean) and the [optimizer](scripts/partial.py). [CostCofinal](TwoPrimeWindows/CostCofinal.lean) proves divergence on divisible tails or when zero is isolated.

**Recovery without cuts.** [The price of recovering earlier residues](RECOVERY.md) counts disjoint intervals that settle even one of their tested residues. [CostRecovery](TwoPrimeWindows/CostRecovery.lean) requires no reciprocal-sum hypothesis. [CostNoCuts](TwoPrimeWindows/CostNoCuts.lean) attains log-log order in this class with no sufficiently late cuts.

**Exact finite recovery.** [The calculator](RECOVERY.md#7-computing-the-recovered-moduli) returns the maximum number of disjoint successful intervals and witnesses at unresolved moduli. [CostKnown](TwoPrimeWindows/CostKnown.lean) proves the gcd test and [CostGreedy](TwoPrimeWindows/CostGreedy.lean) proves optimality. [Independent checks](checks/recovery.txt) compare the Python implementation with full enumeration.

**Sharp order with frequent cuts.** [Power intervals](POWER_GAPS.md) proves the matching $\Omega(\log\log X)$ lower bound if every sufficiently large $(X,X^L]$ contains a cut. See [CostTelescope](TwoPrimeWindows/CostTelescope.lean) for selected cuts, [CostPowerGap](TwoPrimeWindows/CostPowerGap.lean) for the lower bound and [PairedSharp](TwoPrimeWindows/PairedSharp.lean) for the upper bound in this class.

**Current upper bound.** [Recognition with log-log overhead](PAIRED.md) gives one schedule that works at every cutoff and for every profile. [PairedSchedule](TwoPrimeWindows/PairedSchedule.lean) proves both surplus bounds for the constructed set. The [module guide](PAIRED.md#6-verification) also links the [counter](scripts/paired.py) and [exact checks](checks/paired.txt).

**A constraint on the tests.** [Recognition with cube-root overhead](TREE.md) improves on the original construction in the paper. The [combined Lean theorem](TwoPrimeWindows/TreeLower.lean) proves recognition on all profiles, an explicit upper bound at every cutoff and a matching lower bound for this schedule. The [module guide](TREE.md#what-lean-proves) lists the intermediate results. It settles the limiting ratio in the [ternary criterion](TERNARY.md). The [independent integer checks](scripts/check_tree.py) cover finite instances.

**The inverse question.** [What do two costs determine?](SPECTRUM.md) classifies the limit set, computes sharp separation thresholds for the observation intervals and proves exact coincidences of optimal integer budgets. The [Lean theorem map](SPECTRUM.md#7-verification) separates the two kinds of statements. Try the [decoder](scripts/spectrum.py) or inspect the [recorded checks](checks/spectrum.txt).

**Sharp scalar costs.** [The finite inequalities](SCALAR.md#2-uniform-estimates-for-any-multiplier-set) show how the worst budget changes when the length can be chosen last. The [Lean comparison](TwoPrimeWindows/FactorGap.lean) works for endpoints, divisors and signed modular factors. The [module guide](SCALAR.md#7-reproduce-the-results) leads to the proofs, a [cost calculator](scripts/costs.py), a [working constructor](scripts/scalar.py) and [independent checks](scripts/check_scalar.py).

**All lengths and all divisors.** The [common prefix theorem](COMPLETION.md#7-one-finite-set-for-every-prefix), [exact cost on one circle](COMPLETION.md#8-the-exact-prefix-law-on-one-circle) and [uniform theorem for divisor choices](FACTORS.md) are all formalized. See [ReturnPrefixes](TwoPrimeWindows/ReturnPrefixes.lean), [CirclePrefixes](TwoPrimeWindows/CirclePrefixes.lean), [FactorPrefixes](TwoPrimeWindows/FactorPrefixes.lean) and the [independent finite tests](scripts/check_factors.py).

**Choosing positions in advance.** The [universal completion theorem](COMPLETION.md) allows every attainable target and every assignment outside one small set of positions. [Lean verifies](TwoPrimeWindows/ReturnCompletion.lean) the simultaneous conclusions and explicit dimension bound. [The scalar optimum](TwoPrimeWindows/CircleSharp.lean) is also formalized. The probability corollary has a written proof. The [finite checker](scripts/check_completion.py) compares three quantifier orders.

**Counting returns.** [The uniform proportion theorem](DENSITY.md) extends the finite argument to arbitrarily long inputs. [Lean checks](TwoPrimeWindows/ReturnDensity.lean) the unconditional count, the stronger bound after conditioning and a mixed radix version. See the [verification guide](DENSITY.md#verification-guide). The extension to unequal probabilities has a written proof.

**A fixed denominator.** [Marked positions](MARKERS.md) gives a two-interval packing, a list of probes for an unrestricted grid, and the effect of adding a single leading zero. See the [Lean proof for one mark](TwoPrimeWindows/MarkedOne.lean), [module guide](MARKERS.md#4-verification) and [integer checks](checks/marked.txt).

**Restricted digits.** The [near-quadratic return theorem](QUADRATIC.md) proves that the number of multipliers has exponent $1/2$. The optimal surplus under bounded average extras has exponent $1/3$ in $\log X$ for prime power bases. Both statements allow logarithmic factors. See also the [shorter cubic proof](RETURNS.md) and the [independent search](scripts/check_returns.py) for three versions of the finite problem. The [Lean proof](TwoPrimeWindows/ReturnTheorem.lean) covers the Fourier kernel, both frequency packings, the choice of deletions and the numerical inequalities giving the length bound with an explicit constant. See the [module guide](QUADRATIC.md#what-has-been-formalized).

## Results in reading order

| Pages | Question and result | What to inspect |
|---|---|---|
| 3–6 | How many moduli suffice? Theorem 1 gives the optimal asymptotic leading constant for every integer $s\ge3$. | Written packing argument and explicit schedule. [Block lemma in Lean](TwoPrimeWindows/RadixBlock.lean) and [finite checks](scripts/check_optimal_sampling.py). |
| 7–8 | How many choices survive? Theorem 2 gives a product rule for varying rows with nested ends. | [One-step count](TwoPrimeWindows/Branching.lean) and [coding equivalence](TwoPrimeWindows/RowCoding.lean) in Lean. The dimension, rate and nonrational full-rate construction are written arguments. |
| 9–10 | When does a fixed strip force an integer? Theorems A and B include the equality case and a decoder for arbitrary binary data. | [Lean statements and proofs](TwoPrimeWindows/MiddleHidden.lean). Consult [MiddleStrip](TwoPrimeWindows/MiddleStrip.lean) for the direction above threshold. |
| 11–13 | How many consecutive misses can a rational sustain? Theorems 3–5 include the optimal logarithmic coefficient for the first visit and the complete lists of surviving residues. | Written proofs and [finite comparisons](scripts/check_row_information.py). |
| 14–17 | Which pairs miss one of the fixed open thirds? Theorem C gives seven possibilities. Theorem E gives 16 or 18 for large finite rectangles. | [Lean proof of the infinite classification](TwoPrimeWindows/SevenThirds.lean) and [finite enumerator](scripts/check_finite_rectangles.py). |
| 18–22 | How small are the sharp recurring squares? Theorems D and F–H prove the five main thresholds, counting and resilience under sparse deletions. | [Graph, lower witnesses and direct enumeration](scripts/check_recurrent_windows.py) with written proofs. |
| 23–27 | Which single multipliers work uniformly? Theorems I–K classify the multipliers, count finite exceptions and identify rational limits. | Written arguments using Furstenberg's theorem and exact [square](scripts/check_window_law.py), [rectangular](scripts/check_rectangular_windows.py) and [rational](scripts/check_window_shadows.py) computations. |
| 28–29 | What happens at other resolutions? Theorems 6 and 7 give a formula for halves and a terminating test at every resolution. | Written proofs, [calculator](scripts/window_size.py) and [checks of 19 pairs](scripts/check_general_windows.py). |
| 30–31 | Can we use just one modulus per dyadic interval? Theorems L and M give the schedule and a four-reading consequence. | [Lean sequence theorem](TwoPrimeWindows/OnePerInterval.lean) and [simultaneous visits](TwoPrimeWindows/FourReadings.lean). The counting argument for the union of groups is on page 31. |
| 32–35 | When can the readings become dense? Theorems N–P classify nondecreasing budgets and give a moving-target obstruction for bounded budgets. | Written proofs. The remaining gap for a single resolution is stated on page 35. |
| 36–38 | How does this fit the literature? | Verification guide, open questions and references. |

## Results added after the main paper

[A bounded additive error is impossible](SECOND_ORDER.md) settles the first question on page 37. The compactness argument gives arbitrarily many savings in a finite packing. A second proof using product measures gives the stronger conclusion about the size of the counterexample set. The [first theorem and the unconditional corollary](TwoPrimeWindows/SecondOrder.lean) are proved in Lean. The [formalization guide](SECOND_ORDER.md#scope-of-verification) maps each intermediate claim to its proof. The continuum strengthening uses product measures and remains a written proof.

[The gap law](GAP_LAW.md) proves the sharp relation between the approximation exponent and the largest relative gap, and computes both joint dimensions. [Structure](scripts/check_gap_structure.py) certifies the finite inputs for all 19 sharp squares. [Cubic example](scripts/check_cubic_windows.py) checks a repeating path using actual residues independently of the graph traversal. [StripGaps](TwoPrimeWindows/StripGaps.lean) formally proves the two finite implications and the rational-slope criterion for fixed rigid middle-third strips. The general graph and dimension theorems have written proofs.

[Cubic.lean](TwoPrimeWindows/Cubic.lean) proves the cell transition and label formulas, absence of endpoints along digit lifts of the starting residue, the length-$7s$ failed walk at all $s\ge7$, and the six-digit return from any cell. It does not formalize the centered changes or the limiting ratios.

[Cost at common multiples](CUTS.md) proves a matching square-root bound under a restriction on how blocks are organized. [CostCuts](TwoPrimeWindows/CostCuts.lean) and [CostValuation](TwoPrimeWindows/CostValuation.lean) prove the two component inequalities in Lean. The asymptotic deduction, the new construction and the [equivalence with a ternary covering problem](TERNARY.md) are written proofs. The [exact search](scripts/check_cuts.py) certifies small optima and checks finite stages.

[Algebraic returns](ALGEBRAIC_RETURNS.md) gives the exceptional-scale estimate, a cumulative lower bound and the transfer to higher-dimensional grids. The quantitative input is [Bugeaud and Evertse, Theorem 5.1](https://arxiv.org/pdf/0709.1560#page=8). The paper and this supplement concern different hypotheses on the local inputs.

## Scope of the statements

- A profile is specified by compatible integer remainders. In Lean, `Profile.value` can be any representative. The predicates use congruences.
- A theorem about powers of $B$ constrains only the profinite components supported on $B$. For $B=6$ this is the pair at 2 and 3.
- Endpoints are excluded from every open cell. The seven-exception result concerns **three fixed thirds**, with endpoints at $0,1/3,2/3$.
- The sharp square results refer to simultaneous visits inside a square whose upper corner is on the diagonal. The width $w$ in the graph code corresponds to side $w+1$.
- In the asymptotic sampling theorem the counted quantity is the number of distinct selected moduli no greater than $X$. A bound on each individual dyadic interval is a different requirement.
- A finite collection of readings can always be realized by an ordinary integer at its least common multiple. All the recognition theorems are statements about infinite sequences.

## How to check

Use the [pinned toolchain](lean-toolchain) and the Mathlib revision in [lake-manifest.json](lake-manifest.json).

```sh
lake exe cache get
python3 -B scripts/check_lean.py
python3 -B scripts/check_all.py
```

The [root file](TwoPrimeWindows.lean) calls `#print axioms` for the main declarations. The [stored output](checks/lean.txt) uses only `propext`, `Classical.choice`, and `Quot.sound`. The [Lean checker](scripts/check_lean.py) runs `lake build` and `lake env lean TwoPrimeWindows.lean`, checks every axiom query against its declaration and compares the report with [checks/lean.txt](checks/lean.txt). Read those statements to see their scope.

The Python runner compares each report with the checked-in text under [checks](checks/). Use Python 3.9 or later with assertions enabled. These scripts have no third-party dependencies. They include both exact certificate calculations and finite sanity checks of infinite theorems. The general calculator accepts any odd second factor of at least three and an integer resolution of at least two. Its interval and graph sizes may be large.

## Rebuild the paper

Install Tectonic and the Python packages listed in [paper/requirements.txt](paper/requirements.txt). Run

```sh
python3 -m pip install -r paper/requirements.txt
python3 -B paper/build.py
```

The [TeX source](paper/windows.tex) supplies the mathematics. The [build script](paper/build.py) draws the examples, sets PDF metadata, adds navigation, and checks page count, margins and reference links. Rebuilds can differ in PDF metadata and internal identifiers. Compare rendered pages or extracted text for the same typesetting environment.
