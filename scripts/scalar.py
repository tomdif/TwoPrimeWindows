#!/usr/bin/env python3
"""Construct correction positions before any intermediate points are chosen.

Integers p,q specify the starting point p/q. Supply the anchor multipliers
for a finite horizon. Selection and all strict comparisons use exact arithmetic.
"""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction


def rate(low, h):
    rho = Fraction(low, low - 1)
    return 2 + rho * (h - 2) / (h * (h + 1) + rho)


def distance(p, q):
    return min(p % q, -p % q)


def ceiling(t):
    return -(-t.numerator // t.denominator)


def weights(p, q, steps, b):
    # Store q times each weight. The final auxiliary step is used only
    # for a clean predecessor, where its multiplier has no effect.
    scale = b * (b + 1)
    result = []
    x = p % q
    for h in (*steps, b):
        t = distance(x, q)
        x = h * x % q
        result.append(scale * t if (b + 1) * t < q else (b + 1) * distance(x, q))
    return result


def choose(p, q, steps, all_prefixes=True, b=None):
    """Return zero-based positions valid at radius 1/3.

    By default the same set works at every earlier length. The length is
    the number of multipliers, including the step from the last digit.
    The positions need not have minimum cardinality.
    """
    steps = tuple(steps)
    if q < 1 or any(h < 2 for h in steps):
        raise ValueError("Use a positive denominator and multipliers at least two.")
    if b is None:
        b = max(5, max(steps, default=0))
    if b < 5 or any(h > b for h in steps):
        raise ValueError("The bound b must be at least five and cover every step.")
    if not steps:
        return []
    n = len(steps)
    low = min(steps)
    rho = Fraction(low, low - 1)
    mass = b * (b + 1)
    target = Fraction(q * mass, 3)
    w = weights(p, q, steps, b)

    def clean(j):
        return j > 0 and w[j - 1] < q and w[j] < q

    def share(j):
        return rho / (steps[j] + 1)

    # Stop before the first strict crossing. Keep the final index
    # as a boundary even when the potential never crosses.
    marks = []
    before = []
    potential = 0
    for m in range(n):
        if m == n - 1:
            break
        if w[m] < q:
            continue
        extra = clean(m - 1)
        potential += w[m] + (share(m - 1) * w[m - 1] if extra else 0)
        if all_prefixes and potential > target:
            break
        marks.append(m)
        if extra:
            before.append(m - 1)

    chosen = {0, m, *marks, *(j + 1 for j in marks)}
    if clean(m - 1):
        chosen.add(m - 1)
    if all_prefixes:
        groups = defaultdict(list)
        for j in before:
            groups[steps[j]].append(j)
        for h, group in groups.items():
            count = ceiling(rho * len(group) / (h + 1))
            group.sort(key=lambda j: (-w[j], j))
            chosen.update(group[:count])
    else:
        if 3 * len(marks) > mass:
            return marks[:mass // 3 + 1]
        previous = sum(w[j] for j in before)
        if previous + sum(w[j] for j in marks) > target:
            return sorted(marks + before)
        chosen.update(before[:ceiling(Fraction(previous, q))])

    # A largest positive following weight occurs at a right endpoint.
    # In the proof at most 25 further selections are needed.
    outside = set(range(m + 1)) - chosen
    total = sum(w[j + 1] for j in outside)
    while total >= target:
        j = max(outside, key=lambda i: (w[i + 1], i))
        outside.remove(j)
        chosen.add(j)
        total -= w[j + 1]
    return sorted(chosen)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("p", type=int)
    ap.add_argument("q", type=int)
    ap.add_argument("steps", type=int, nargs="+")
    ap.add_argument("--fixed", action="store_true", help="require only the last length")
    ap.add_argument("--bound", type=int, help="upper bound b, at least five")
    args = ap.parse_args()
    keep = choose(args.p, args.q, args.steps, not args.fixed, args.bound)
    print("Zero-based positions", keep)
    print("Position count", len(keep))


if __name__ == "__main__":
    main()
