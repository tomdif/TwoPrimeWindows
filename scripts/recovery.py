#!/usr/bin/env python3
"""Exact recovery on finite prefixes of a residue schedule.

Work with b = a + D*y.  The known divisor D absorbs every forced
congruence. Independent conditions on y are kept in coprime CRT tables.
A maximum size per table prevents accidental unbounded enumerations.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import reduce
from math import gcd, prod


@dataclass(frozen=True)
class Part:
    period: int
    residues: tuple


@dataclass(frozen=True)
class Row:
    test: int
    period: int
    survivors: int
    known: int
    cut: bool
    recovered: tuple
    pivot: int
    storage: int


def _check(size, limit):
    if size > limit:
        raise ValueError(f"CRT table exceeds {limit} rows. Increase --limit if feasible.")


def _constraint(s, a, known, q, limit):
    """All y modulo q/g with a + D*y in the closed arc at q."""
    g = gcd(known, q)
    n = q // g
    radius = q // s
    low = -radius + (a + radius) % g
    count = (radius - low) // g + 1
    _check(count, limit)
    inv = pow(known // g, -1, n)
    return Part(n, tuple(((z-a) // g * inv) % n for z in range(low, radius+1, g)))


def _intersect(left, right, limit):
    """Join on the common remainder. Each compatible pair occurs once."""
    n, m = left.period, right.period
    g = gcd(n, m)
    inv = pow(n // g, -1, m // g)
    fibers = {}
    for z in right.residues:
        fibers.setdefault(z % g, []).append(z)
    out = []
    for y in left.residues:
        for z in fibers.get(y % g, ()):
            k = ((z-y) // g * inv) % (m // g)
            out.append(y + n*k)
            _check(len(out), limit)
    return Part(n * (m // g), tuple(out))


def _update(s, a, known, parts, q, limit):
    row = _constraint(s, a, known, q, limit)
    apart, common = [], []
    for table in parts:
        if gcd(table.period, row.period) == 1:
            apart.append(table)
        else:
            common.append(table)
    for table in sorted(common, key=lambda t: len(t.residues)):
        row = _intersect(row, table, limit)

    # Factor out all newly forced divisibility. In the untouched tables
    # the change of variable y = d*y' is an invertible permutation.
    d = reduce(gcd, row.residues, row.period)
    if d > 1:
        moved = []
        for table in apart:
            m = table.period
            inv = pow(d, -1, m)
            moved.append(Part(m, tuple((v*inv) % m for v in table.residues)))
        apart = moved
    if row.period > d:
        apart.append(Part(row.period // d, tuple(z // d for z in row.residues)))
    return known*d, apart


@dataclass(frozen=True)
class Recovery:
    base: int
    anchor: int
    initial: int
    rows: tuple
    parts: tuple

    @property
    def known(self):
        return self.rows[-1].known if self.rows else self.initial

    @property
    def intervals(self):
        """Pairs (p,U) for a maximum disjoint collection of [p,U]."""
        return tuple((row.pivot, row.test) for row in self.rows if row.pivot)

    def witness(self, p):
        """Return an alternative b, or None if this prefix forces b = a mod p."""
        if not isinstance(p, int) or p < 1:
            raise ValueError("the modulus must be a positive integer")
        if self.known % p == 0:
            return None
        period = self.known * prod(t.period for t in self.parts)
        if period % p:
            return self.anchor + period
        need = p // gcd(self.known, p)
        for table in self.parts:
            m = table.period
            g = gcd(need, m)
            if g > 1:
                v = next(x for x in table.residues if x % g)
                other = period // self.known // m
                y = other * ((v * pow(other, -1, m)) % m)
                z = self.anchor + self.known*y
                return (z + period//2) % period - period//2
        raise AssertionError("the CRT decomposition lost a factor")


def scan(base, tests, anchor=0, initial=1, limit=250000):
    """Read distinct positive tests in increasing order, starting at a mod M."""
    if not all(isinstance(x, int) for x in (base, anchor, initial, limit)):
        raise ValueError("expected integers")
    if base < 3 or initial < 1 or limit < 1:
        raise ValueError("need base >= 3, initial modulus >= 1 and limit >= 1")
    tests = set(tests)
    if any(not isinstance(q, int) or q < 1 for q in tests):
        raise ValueError("tests must be positive integers")
    known = initial
    unforced, parts = [], []
    end, previous = 0, 1
    for q in sorted(tests):
        if base * min(anchor % q, -anchor % q) > q:
            raise ValueError(f"the anchor hits at {q}")
        known, parts = _update(base, anchor, known, parts, q, limit)
        period = known * prod(t.period for t in parts)
        survivors = prod(len(t.residues) for t in parts)
        unforced.append(q)
        found = tuple(p for p in unforced if known % p == 0)
        unforced = [p for p in unforced if known % p]
        # Earliest finishing interval wins. Any tested p > end that is
        # newly recovered at this finish gives the same next start time.
        pivot = next((p for p in found if p > end), 0)
        if pivot:
            end = q
        row = Row(q, period, survivors, known, q % previous == 0,
                  found, pivot, sum(len(t.residues) for t in parts))
        yield row, tuple(parts)
        previous *= q // gcd(previous, q)


def analyze(base, tests, anchor=0, initial=1, limit=250000):
    """Keep the history of forced moduli and the final tables for witnesses."""
    rows, parts = [], ()
    for row, parts in scan(base, tests, anchor, initial, limit):
        rows.append(row)
    return Recovery(base, anchor, initial, tuple(rows), parts)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("base", type=int, help="denominator s of the endpoint")
    parser.add_argument("tests", type=int, nargs="+", help="tested moduli")
    parser.add_argument("--anchor", type=int, default=0, help="integer a")
    parser.add_argument("--initial", type=int, default=1, help="initial modulus M")
    parser.add_argument("--limit", type=int, default=250000, help="rows per CRT table")
    parser.add_argument("--witness", type=int, nargs="+", metavar="P",
                        help="show an alternative integer at these moduli if possible")
    args = parser.parse_args()
    try:
        r = analyze(args.base, args.tests, args.anchor, args.initial, args.limit)
        witness = [(p, r.witness(p)) for p in (args.witness or ())]
    except ValueError as e:
        parser.error(str(e))
    print("test   period   survivors   known   cut   newly recovered")
    for row in r.rows:
        print(row.test, row.period, row.survivors, row.known, int(row.cut),
              ",".join(map(str, row.recovered)) or "-", sep="   ")
    print("Maximum disjoint intervals:", len(r.intervals), r.intervals)
    for p, b in witness:
        print(f"Modulo {p}:", "forced" if b is None else f"alternative b = {b}")


if __name__ == "__main__":
    main()
