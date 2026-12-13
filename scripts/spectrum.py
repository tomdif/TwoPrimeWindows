#!/usr/bin/env python3
"""Decode the finite cost intervals and compute the exact rate spacing."""
from argparse import ArgumentParser
from fractions import Fraction

from costs import fixed_center
from scalar import rate


# Off this list only (2,k) with k >= 10 and (m,m) with m >= 5 remain.
SMALL = ([(2, h) for h in range(3, 10)] + [(3, h) for h in range(3, 10)]
         + [(4, h) for h in range(4, 6)])


def key(pair):
    """One representative of each rate, including its ties."""
    return {(2, 6): (2, 4), (2, 10): (2, 3), (3, 5): (2, 3),
            (6, 6): (3, 3)}.get(pair, pair)


def closest(t):
    """A closest unequal pair of rates among all admitted pairs with h <= t."""
    if t < 3:
        raise ValueError("The cap must be at least three.")
    if t == 3:
        return (2, 3), (3, 3)
    if t == 4:
        return (2, 3), (3, 4)
    if t == 5:
        return (4, 5), (4, 4)
    if t <= 11:
        return (3, 4), (3, 6)
    if t == 12:
        return (4, 5), (2, 12)
    if t <= 15:
        return (5, 5), (2, 13)
    if t <= 48:
        return (2, 16), (7, 7)
    m = (t - 1) // 2
    return (2, 2*m + 1), (m, m)


def spacing(t):
    high, low = closest(t)
    return rate(*high) - rate(*low)


def joint_gap(t):
    if t < 9:
        raise ValueError("The joint formula requires a cap of at least nine.")
    return Fraction(t*t - 5*t + 2, (t-1)**2*t*t)


def prefix_center(pair, b):
    return rate(*pair)*b*b/3


def tail(first, last, pair_at, b, y):
    """Bracket an interval on a decreasing sequence by binary search."""
    lo, hi = first, last + 1
    while lo < hi:
        mid = (lo + hi) // 2
        if prefix_center(pair_at(mid), b) > y + 11:
            lo = mid + 1
        else:
            hi = mid
    while lo <= last:
        pair = pair_at(lo)
        if prefix_center(pair, b) < y - 11:
            break
        yield pair
        lo += 1


def candidates(b, prefix, fixed=None, cap=None):
    """All (minimum, maximizing step) pairs compatible with the intervals.

    The final maximum b is known. The optional cap bounds just the maximizing
    step. The output is a necessary list for the exact costs. It includes
    both maximizing steps when they tie. Use integers or Fractions as input.
    """
    if b < 5:
        raise ValueError("The maximum must be at least five.")
    t = b if cap is None else cap
    if not 3 <= t <= b:
        raise ValueError("The cap must be between three and the maximum.")
    y = Fraction(prefix)
    pairs = [p for p in SMALL if p[1] <= t and abs(prefix_center(p, b) - y) <= 11]
    pairs.extend(tail(10, t, lambda k: (2, k), b, y))
    pairs.extend(tail(5, t, lambda m: (m, m), b, y))
    result = []
    for low, h in pairs:
        # The minimum and maximum must themselves be allowed steps.
        if rate(low, h) < max(rate(low, low), rate(low, b)):
            continue
        if fixed is not None:
            f = fixed_center(low, b)
            if not f - 7 < fixed <= f + 13:
                continue
        result.append((low, h))
    return sorted(result)


def common_reading(b):
    """Two integer observations fitting exactly 66 candidates."""
    if b < 5000:
        raise ValueError("The common-reading construction starts at 5000.")
    w = 5 + (-(2*b*b + b + 3)) % 3
    y = (2*b*b + b + w - 2) // 3 + 11
    x = (2*(b*b - b) + 2) // 3
    return x, y


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("b", type=int, help="maximum allowed multiplier")
    ap.add_argument("--cap", type=int, help="upper bound on the maximizing step")
    ap.add_argument("--prefix", type=Fraction, help="prefix budget H")
    ap.add_argument("--fixed", type=Fraction, help="optional fixed-length budget F")
    ap.add_argument("--example", action="store_true",
                    help="generate the sharp 66-candidate readings for b at least 5000")
    a = ap.parse_args()
    b, t = a.b, a.b if a.cap is None else a.cap
    if b < 5 or not 3 <= t <= b:
        ap.error("Require b >= 5 and 3 <= cap <= b.")
    if a.example:
        if b < 5000 or any(v is not None for v in (a.prefix, a.fixed, a.cap)):
            ap.error("Use --example alone with b >= 5000.")
        a.fixed, a.prefix = common_reading(b)
        print(f"Example interval readings F = {a.fixed}, H = {a.prefix}")
    if a.prefix is None and a.fixed is not None:
        ap.error("--fixed requires --prefix")
    d = spacing(t)
    print(f"Minimum rate separation for cap {t} is {d}, attained by {closest(t)}")
    print("Prefix intervals separate distinct rates at this cap:", b*b*d > 66)
    if b < 10:
        print("Some pairs in the spacing theorem may be unavailable at this maximum.")
    if t >= 9 and b >= 666:
        print("Both intervals recover the minimum and rate:", b*b*joint_gap(t) > 66)
    if a.prefix is None:
        return
    pairs = candidates(b, a.prefix, a.fixed, t)
    print("Pairs meeting the necessary interval tests:", len(pairs))
    for low, h in pairs:
        print(f"l = {low}, h = {h}, rate = {rate(low, h)}")


if __name__ == "__main__":
    main()
