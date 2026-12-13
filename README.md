# Two-prime windows

A compatible residue system gives a point of the circle at every positive modulus. How much of this data does it take to distinguish an ordinary integer from a nonintegral system?

**Seven exceptions.** Divide the least nonnegative residue modulo $2^i3^j$ by that modulus, for every $i,j\ge0$. At least one of the three open thirds of the circle is missed forever **if and only if** the 2-adic and 3-adic components are the same integer from
$$
                 0,\quad \pm1,\quad \pm2,\quad \pm4.
$$
The statement refers only to those two components. A global profile can have arbitrary components at the other primes. [Lean theorem](TwoPrimeWindows/SevenThirds.lean) · [Finite cover](TwoPrimeWindows/SevenCover.lean) · [Stabilization](TwoPrimeWindows/SevenStable.lean)

**Sharp recurrence.** Divide the circle into $r$ equal open cells, omitting endpoints. Consider successive squares of exponents $[n-w,n]^2$ for $2^i p^j$. For every pair of local components that do not represent a common rational, the next table gives the least side $w+1$ that meets all cells infinitely often. The quantifier over pairs is essential.

| Second prime | Cells | Earlier sufficient side | Sharp recurrent side | Smallest side for the uniform multiplier certificate |
|---:|---:|---:|---:|---:|
| 3 | 3 | 5 | **3** | 5 |
| 3 | 4 | 8 | **5** | 8 |
| 5 | 3 | 10 | **6** | 10 |
| 5 | 4 | 10 | **6** | 10 |
| 5 | 5 | 14 | **6** | 13 |

The distinction comes from comparing successive compatible residues. A point that causes one window to fail may have no continuation through many more failures. The [graph computation](scripts/check_recurrent_windows.py) checks all the relevant grid cells and gives explicit lower examples. The [multiplier computation](scripts/check_window_law.py) solves a different uniform implication for every real input. These two tables use proofs with finite integer checks. They are separate from the Lean theorem above.

## Checking the mathematics

Use the Lean version in [lean-toolchain](lean-toolchain) and the pinned Mathlib revision in [lake-manifest.json](lake-manifest.json). From the repository root run

```sh
lake exe cache get
lake build
lake env lean TwoPrimeWindows.lean
python3 -B scripts/check_all.py
```

The first command fetches the Mathlib build cache on a fresh checkout. The root file prints the axioms of the principal Lean theorems. The Python checks require Python 3.9 or newer and the standard library. They use exact arithmetic, with a second direct enumeration for the sharp windows. The runner compares the results with the [recorded checks](checks/).

The Lean proofs also cover the [exact strip threshold and hidden binary sequences](TwoPrimeWindows/MiddleHidden.lean), the [global test](TwoPrimeWindows/MiddleGlobal.lean), and [one test per dyadic interval](TwoPrimeWindows/OnePerInterval.lean). These are mathematical theorems about infinite profiles. A finite transcript alone can always be matched by an ordinary integer.

## Background and scope

This work develops the questions and examples in *Two Primes and the Middle Third*, research note dated 13 December 2026. That note gives the earlier sufficient sizes in the table. The aim here is exact recurrence, classification of exceptions and sparse integer recognition. No priority claim is made.
