#!/usr/bin/env python3
"""Exact overlap tests for finite products of prime-power clocks.

Order the points lexicographically with the final register changing fastest.
The threshold and law commands work without constructing the group.
"""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import product
from json import dumps, load
from math import isqrt, prod
import sys


def validate(p, powers):
    if p < 2 or any(p % i == 0 for i in range(2, isqrt(p)+1)):
        raise ValueError("the base must be prime")
    if not powers or min(powers) < 1:
        raise ValueError("supply one or more positive exponents")


def threshold(p, powers):
    """Maximum size of a minimally varying family, attained by binary rows."""
    validate(p, powers)
    return len(powers) + max(1, sum(e >= 2 for e in powers))


def law(m, t):
    """Fixed point probabilities for the digit cycle, normalized for unused digits.

    The alphabet m may be composite. Each split contributes an independent
    map x -> x + c + [x >= u] - [x >= v] on the circle with m positions.
    A cycle of translations with no split has the t=0 law.
    """
    if m < 2 or t < 0:
        raise ValueError("expected alphabet >= 2 and nonnegative split count")
    tail = [Fraction(m*m-j*(j-1), m*m)**t for j in range(1, m+1)]
    tail.append(Fraction(0))
    mass = [(tail[j-1]-tail[j])/j for j in range(1, m+1)]
    return (1-sum(mass), *mass)


def sharp_law(p, powers):
    """Actual count distribution of example(), for singleton tests."""
    validate(p, powers)
    t = sum(e >= 2 for e in powers)
    if not t:
        return {0: Fraction(p-1, p), 1: Fraction(1, p)}
    factor = p**(sum(powers)-len(powers)-t)
    return {h*factor: weight for h, weight in enumerate(law(p, t))}


def points(dims):
    return product(*(range(n) for n in dims))


def plus(a, b, dims):
    return tuple((x+y) % n for x, y, n in zip(a, b, dims))


def errors(x, p, powers):
    """Coordinates and a final sum, or consecutive differences of digits."""
    if max(powers) == 1:
        return (*x, sum(x) % p)
    vertices = []
    for value, e in zip(x, powers):
        vertices.append(value % p)
        if e > 1:
            vertices.append(value//p % p)
    return tuple((b-a) % p for a, b in zip(vertices, vertices[1:]+vertices[:1]))


def example(p, powers, sizes=None):
    """Rows with prescribed weights k_i/p and no varying proper subfamily."""
    n = threshold(p, powers)
    if sizes is None:
        sizes = [1]*n
    if len(sizes) != n or min(sizes) < 1 or max(sizes) >= p:
        raise ValueError(f"expected {n} sizes between 1 and {p-1}")
    dims = [p**e for e in powers]
    return tuple(zip(*(tuple(int(u < k) for u, k in zip(errors(x, p, powers), sizes))
                       for x in points(dims))))


def supports(p, powers, rows):
    """Nonzero active frequency vectors by a prime-power cyclotomic test."""
    validate(p, powers)
    dims = [p**e for e in powers]
    n = prod(dims)
    if any(len(row) != n or any(type(a) is not int for a in row) for row in rows):
        raise ValueError(f"each row must contain {n} integers")
    count = [set() for _ in rows]
    # For exponent m the primitive polynomial is 1+X^(m/p)+...+X^((p-1)m/p).
    m = max(dims)
    space = list(points(dims))
    seen = {space[0]}
    for k in space:
        if k in seen:
            continue
        orbit = {tuple(a*b % d for a, d in zip(k, dims))
                 for b in range(m) if b % p}
        seen.update(orbit)
        freq = [a*(m//d) for a, d in zip(k, dims)]
        slots = [sum(a*b for a, b in zip(freq, x)) % m for x in space]
        for i, row in enumerate(rows):
            buckets = [0]*m
            for c, a in zip(slots, row):
                buckets[c] += a
            if buckets[m//p:] != buckets[:-(m//p)]:
                count[i].update(orbit)
    return tuple(tuple(sorted(v)) for v in count)


def shortest(dims, active):
    """Keep one shortest nonempty path per sum. The empty path is kept separately."""
    zero = (0,)*len(dims)
    states = {zero: ()}
    best = None
    for i, group in enumerate(active):
        nxt = states.copy()
        for u, path in states.items():
            if best and len(path)+1 >= len(best):
                continue
            for k in group:
                v = plus(u, k, dims)
                if v == zero:
                    best = path + ((i, k),)
                    if len(best) == 2:
                        return best
                elif v not in nxt or len(nxt[v]) > len(path)+1:
                    nxt[v] = path + ((i, k),)
        states = nxt
    return best


def witness(p, powers, rows):
    active = supports(p, powers, rows)
    return shortest([p**e for e in powers], active)


def report(p, powers, rows):
    active = supports(p, powers, rows)
    path = shortest([p**e for e in powers], active)
    print("ones or row sums", *map(sum, rows))
    print("nonzero frequencies per row", *map(len, active))
    if path is None:
        print("every subfamily is invariant")
    else:
        print("smallest varying subfamily", *(i for i, _ in path))
        print("active frequencies summing to zero", *(v for _, v in path))


def main():
    parser = ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(required=True, dest="action")
    for cmd, desc in [
        ("threshold", "sharp size and the distribution for singleton tests"),
        ("example", "generate a binary example and verify its minimum witness"),
        ("test", "read a JSON array of integer rows on standard input"),
    ]:
        item = sub.add_parser(cmd, help=desc)
        item.add_argument("p", type=int, help="prime")
        item.add_argument("powers", type=int, nargs="+", help="positive exponents")
        if cmd == "example":
            item.add_argument("--sizes", nargs="+", type=int, help="one numerator per row")
            item.add_argument("--json", action="store_true", help="emit only a JSON array of rows")
        if cmd == "threshold":
            item.add_argument("--law", action="store_true", help="print singleton count probabilities")
    item = sub.add_parser("law", help="normalized digit cycle law for any alphabet")
    item.add_argument("alphabet", type=int)
    item.add_argument("splits", type=int)
    args = parser.parse_args()
    try:
        if args.action == "law":
            for h, weight in enumerate(law(args.alphabet, args.splits)):
                print(h, weight)
            return
        p, powers = args.p, args.powers
        n = threshold(p, powers)
        if args.action == "threshold":
            print("registers", len(powers), "repeated", sum(e >= 2 for e in powers))
            print("maximum first failure", n)
            if args.law:
                for h, weight in sharp_law(p, powers).items():
                    print(h, weight)
        elif args.action == "example":
            rows = example(p, powers, args.sizes)
            if args.json:
                print(dumps(rows))
            else:
                report(p, powers, rows)
        else:
            rows = load(sys.stdin)
            if not isinstance(rows, list) or not all(isinstance(r, list) for r in rows):
                raise ValueError("expected a JSON array of arrays")
            report(p, powers, rows)
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
