#!/usr/bin/env python3
"""Detect hidden dependence among periodic integer words using exact arithmetic."""
from argparse import ArgumentParser
from functools import lru_cache
from math import gcd, isqrt, lcm, prod

from phases import part


@lru_cache(maxsize=8192)
def divisors(n):
    if n < 1:
        raise ValueError("a word must have positive length")
    lo = [d for d in range(1, isqrt(n)+1) if n % d == 0]
    return tuple(lo + [n//d for d in reversed(lo) if d*d != n])


def energies(row):
    """Squared Fourier magnitudes summed over modes of each exact order."""
    if not row or any(not isinstance(x, int) for x in row):
        raise ValueError("expected a nonempty word with integer entries")
    result = {}
    for d in divisors(len(row)):
        # Aggregate by class modulo d and subtract all lower orders.
        v = [0]*d
        for i, x in enumerate(row):
            v[i % d] += x
        total = d * sum(x*x for x in v)
        result[d] = total - sum(u for e, u in result.items() if d % e == 0)
    return result


def active(row):
    return tuple(d for d, energy in energies(row).items() if d > 1 and energy)


@lru_cache(maxsize=8192)
def add_orders(d, e):
    """Orders that a sum of two elements of Q/Z can have."""
    g = gcd(d, e)
    free = part(g, (d//g)*(e//g))
    n = lcm(d, e)
    # Equal positive depths at two force a drop in the order.
    return tuple(n//u for u in divisors(free) if free % 2 or u % 2 == 0)


def shortest(supports):
    """One smallest varying subfamily, with a certificate in frequency orders.

    Each path entry is (index, frequency order, new partial-sum order).
    The empty tuple means every subfamily is invariant.
    """
    states = {1: ()}
    best = ()
    for i, choices in enumerate(supports):
        nxt = states.copy()
        for e in choices:
            if e < 2:
                raise ValueError("frequency orders must exceed one")
            for d, path in states.items():
                if best and len(path)+1 >= len(best):
                    continue
                for r in add_orders(d, e):
                    if r == 1:
                        best = path + ((i, e, r),)
                        if len(best) == 2:
                            return best
                    elif r not in nxt or len(path)+1 < len(nxt[r]):
                        nxt[r] = path + ((i, e, r),)
        states = nxt
    return best


def report(rows):
    supports = tuple(map(active, rows))
    print("common period", lcm(*map(len, rows)))
    for i, (row, orders) in enumerate(zip(rows, supports)):
        print(i, "length", len(row), "sum", sum(row), "active orders", *orders)
    path = shortest(supports)
    if not path:
        print("every subfamily is invariant")
    else:
        print("smallest varying subfamily", *(step[0] for step in path))
        print("chosen orders", *(step[1] for step in path))
        print("partial sum orders", *(step[2] for step in path))


def counts(rows, phases):
    if len(rows) != len(phases):
        raise ValueError("give one shift per row")
    n = lcm(*map(len, rows))
    return sum(prod(w[(t+a) % len(w)] for w, a in zip(rows, phases)) for t in range(n))


def check_primes(primes):
    if len(primes) < 2 or len(set(primes)) != len(primes):
        raise ValueError("use two or more distinct primes")
    if any(p < 2 or len(divisors(p)) != 2 for p in primes):
        raise ValueError("expected primes")


def digit_cycle(primes, split):
    """Split the vertices in split (a set of primes) into two tests."""
    check_primes(primes)
    if not set(split) <= set(primes):
        raise ValueError("split primes must occur in the cycle")
    rows = []
    for i, p in enumerate(primes):
        q = primes[(i+1) % len(primes)]
        if p in split:
            rows.append(tuple(int(t//p == t % p) for t in range(p*p)))
            rows.append(tuple(int(t % q == (t//p % p) % q) for t in range(p*p*q)))
        else:
            rows.append(tuple(int(t % q == (t % p) % q) for t in range(p*q)))
    return tuple(rows)


def digit_phases(primes, split, h):
    """Choose phases attaining h hits in the basic period."""
    check_primes(primes)
    m = min(primes)
    if not 0 <= h <= m:
        raise ValueError("count out of range")
    shifts = []
    for i, p in enumerate(primes):
        q = primes[(i+1) % len(primes)]
        if p in split:
            shifts.append(0)
        a = 0
        if q == m:
            a = p-h
            if p in split:
                a += (-a * pow(p*p, -1, m) % m) * p*p
        shifts.append(a)
    return tuple(shifts)


def exceptional(q, p=3):
    """A first failure with five rows at period 2*p*q**6 for distinct odd primes."""
    check_primes((2, p, q))

    def delta(x):
        return (x == 0) - (x == 1)

    def gate(t, j):
        factor = delta(t//(q**(j-1)) % q) if j else 1
        return int(t//(q**(3+j)) % q < 1+(1-2*(t % 2))*delta(t % p)*factor)

    rows = [tuple(int(t//(q*q) == 0) for t in range(q**3)),
            tuple(int(t % 2 == (t//(q*q) % q != 0)) for t in range(2*q**3))]
    for j in range(3):
        rows.append(tuple(gate(t, j) for t in range(2*p*q**(4+j))))
    return tuple(rows)


def distribution(q, p=3):
    """Exact law of the joint count for independent uniform shifts."""
    from fractions import Fraction
    check_primes((2, p, q))
    mean = p*q*q
    law = {mean+i: Fraction(0) for i in (-4, -2, 0, 2, 4)}
    for h, weight in [(1, q-1), (q-1, 1)]:
        prob = Fraction(h, q*q)
        for d, chance in [(2, prob*prob), (1, 2*prob*(1-2*prob))]:
            mass = Fraction(12*weight, p*p*q*q)*chance
            for sign in (-1, 1):
                law[mean+2*sign*d] += mass
                law[mean] -= mass
    law[mean] += 1
    return law


def five_shifts(q, p, offset):
    """A witness of a specified offset from the mean, in constant many CRT steps."""
    check_primes((2, p, q))
    if offset not in (-4, -2, 0, 2, 4):
        raise ValueError("offset must be zero, plus or minus two, or plus or minus four")

    def lift(a, b, c):
        return c + q*q * (((a*p+b*(p+1)-c) * pow(q*q, -1, 2*p)) % (2*p))

    # Put the first row at phase zero and the first gate at p-coordinate -1.
    # The boundary of the B window is at k. The last two phases shift low digits.
    k, u, v = {0: (q*q, 0, 0), 2: (1, 0, 0), 4: (q, 1, 1)}[abs(offset)]
    c = q*q-k
    c += ((c + int(offset in (-2, 4))) % 2) * q**3
    return 0, c, lift(0, p-1, 0), lift(0, 0, u), lift(0, 0, v)

def main():
    parser = ArgumentParser(description=__doc__)
    groups = parser.add_subparsers(dest="which", required=True)
    words = groups.add_parser("binary", help="a binary string per periodic pattern")
    words.add_argument("rows", nargs="+", metavar="bits")
    cycle = groups.add_parser("cycle", help="construct a first failure")
    cycle.add_argument("primes", nargs="+", type=int)
    cycle.add_argument("--split", type=int, nargs="*", help="default is all primes")
    cycle.add_argument("--hits", type=int, help="exhibit shifts attaining this count")
    extra = groups.add_parser("five", help="exceptional even period, twice a prime times a sixth power")
    extra.add_argument("prime", type=int, nargs="?", default=5)
    extra.add_argument("--other", type=int, default=3, help="second odd prime (default 3)")
    args = parser.parse_args()
    try:
        if args.which == "binary":
            if any(not s or set(s)-set("01") for s in args.rows):
                raise ValueError("use nonempty binary strings")
            report([tuple(map(int, s)) for s in args.rows])
        elif args.which == "cycle":
            split = args.primes if args.split is None else args.split
            rows = digit_cycle(args.primes, split)
            report(rows)
            print("attainable counts", 0, "through", min(args.primes))
            if args.hits is not None:
                shifts = digit_phases(args.primes, split, args.hits)
                print("shifts", *shifts)
        else:
            q, p = args.prime, args.other
            rows = exceptional(q, p)
            report(rows)
            for total, prob in distribution(q, p).items():
                shifts = five_shifts(q, p, total-p*q*q)
                print("shifts", *shifts, "hits", counts(rows, shifts), "probability", prob)
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
