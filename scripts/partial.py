#!/usr/bin/env python3
"""Maximum product of partial recovery gains on a finite schedule."""
from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction
from math import gcd

from recovery import scan


@dataclass(frozen=True)
class Interval:
    test: int
    end: int
    k: int
    choices: int
    maximum: int

    def gain(self, base):
        return Fraction(base*self.k, base*self.k - 1)


def magnitudes(s, p, row, parts, limit=250000):
    """All possible distances from the anchor, in slots, up to p/s.

    Only the projected local tables are combined. Each entry can be
    extended to a complete survivor by the Chinese remainder theorem.
    """
    if p < 1 or row.period % p:
        raise ValueError("target must divide the current period")
    target = p // gcd(p, row.known)
    modulus, values = 1, (0,)
    for part in parts:
        n = gcd(part.period, target)
        if n == 1:
            continue
        projected = {z % n for z in part.residues}
        if len(values)*len(projected) > limit:
            raise ValueError(f"projected table exceeds {limit} rows at {p}")
        inv = pow(modulus, -1, n)
        values = tuple(x + modulus*((y-x)*inv % n)
                       for x in values for y in sorted(projected))
        modulus *= n
    assert modulus == target
    slots = (row.known*z % p for z in values)
    ds = (min(i, p-i) for i in slots)
    return {d for d in ds if s*d <= p}


def precision(s, p, ds, anchor):
    """Least K certified by the list size or by the strict threshold."""
    j = max(ds)
    gap = p - s*j
    if gap < s*abs(anchor):
        return None
    if not gap:
        return len(ds)
    # (s*(k+1)-1)*j < k*p is equivalent to (s-1)*j < k*gap.
    return min(len(ds), (s-1)*j // gap + 1)


def optimal(base, tests, anchor=0, initial=1, limit=250000):
    """Weighted interval scheduling over all tested starts and finishes."""
    best = [Fraction(1)]
    links = [None]
    positions = []
    for row, tables in scan(base, tests, anchor, initial, limit):
        positions.append(row.test)
        score, link = best[-1], (len(best)-1, None)
        for i, p in enumerate(positions):
            ds = magnitudes(base, p, row, tables, limit)
            k = precision(base, p, ds, anchor)
            if k is None:
                continue
            choice = Interval(p, row.test, k, len(ds), max(ds))
            candidate = best[i]*choice.gain(base)
            if candidate > score:
                score, link = candidate, (i, choice)
        best.append(score)
        links.append(link)
    at, path = len(best) - 1, []
    while at:
        at, chosen = links[at]
        if chosen is not None:
            path.append(chosen)
    return best[-1], tuple(reversed(path))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("base", type=int)
    parser.add_argument("tests", nargs="+", type=int)
    parser.add_argument("--anchor", type=int, default=0)
    parser.add_argument("--initial", type=int, default=1)
    parser.add_argument("--limit", type=int, default=250000)
    args = parser.parse_args()
    try:
        score, path = optimal(args.base, args.tests, args.anchor,
                              args.initial, args.limit)
    except ValueError as e:
        parser.error(str(e))
    print("test   end   magnitudes   largest   K   gain")
    for x in path:
        print(x.test, x.end, x.choices, x.maximum, x.k, x.gain(args.base), sep="   ")
    print("Best product:", score)


if __name__ == "__main__":
    main()
