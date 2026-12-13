#!/usr/bin/env python3
"""Exact uniform budget intervals for correction on a single circle."""
from argparse import ArgumentParser
from fractions import Fraction

from scalar import ceiling, rate


def peak(alphabet):
    """Find a maximizing step, preferring the smaller in a tie."""
    left = max((i for i in alphabet if i <= 4), default=None)
    right = min((i for i in alphabet if i >= 5), default=None)
    if left is None:
        return right
    if right is None or (left - 2)*(right - 2) >= 8:
        return left
    return right


def fixed_center(low, b):
    return Fraction(2*(b*b - b), 3) + Fraction(b, 3*(low - 1))


def bounds(alphabet):
    """Return inclusive integer intervals for F, H and H minus F.

    All three splitting rules are covered. For the difference the two
    sides may even use different rules.
    """
    alphabet = set(alphabet)
    if not alphabet or min(alphabet) < 2 or max(alphabet) < 5:
        raise ValueError("Use multipliers at least two and maximum at least five.")
    low, b = min(alphabet), max(alphabet)
    f = fixed_center(low, b)
    h = rate(low, peak(alphabet))*b*b/3
    fixed = (max(0, f // 1 - 6), f // 1 + 13)
    prefix = (ceiling(h) - 11, h // 1 + 11)
    gap = (prefix[0] - fixed[1], prefix[1] - fixed[0])
    return fixed, prefix, gap


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("alphabet", type=int, nargs="+", help="allowed multipliers")
    args = ap.parse_args()
    values = set(args.alphabet)
    try:
        prices = bounds(values)
    except ValueError as ex:
        ap.error(str(ex))
    print("Minimum, maximizing step, maximum", min(values), peak(values), max(values))
    for name, (lo, hi) in zip(["F", "H", "H - F"], prices):
        print(f"{lo} <= {name} <= {hi}")


if __name__ == "__main__":
    main()
