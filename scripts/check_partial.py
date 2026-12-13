#!/usr/bin/env python3
"""Finite audits of the arc bound and the interval optimizer."""
from fractions import Fraction
from functools import lru_cache
from itertools import product, combinations
from math import lcm
from random import Random

from partial import magnitudes, optimal, precision
from recovery import scan


def circles():
    count = tight = 0
    for s in (3, 4, 5):
        for p in range(1, 10):
            arcs = [[(x+i) % p for i in range(p//s+1)] for x in range(p)]
            for weights in product(range(3), repeat=p):
                total = sum(weights)
                if not total:
                    continue
                occupied = [i for i in range(p) if weights[i]]
                distances = {(x-y) % p for x in occupied for y in occupied
                             if s*((x-y) % p) <= p}
                k = precision(s, p, distances, 0)
                best = max(sum(weights[i] for i in row) for row in arcs)
                assert k*total <= (s*k-1)*best
                tight += k*total == (s*k-1)*best
                count += 1
    print("Weighted circles:", count, "cases,", tight, "equalities")


def polygons():
    count = 0
    for s in range(3, 23):
        for k in range(1, 41):
            p = s*k-1
            # On the full grid p/s is not integral. The longest admissible
            # integer offset is k-1 and the heaviest arc holds k points.
            assert p//s == k-1
            assert precision(s, p, set(range(k)), 0) == k
            assert (s*(k+1)-1)*(k-1) < k*p
            # At the first excluded endpoint the next polygon violates
            # the previous lower bound on the fraction retained.
            q = s*(k+1)-1
            assert q//s == k
            assert (s*k-1)*(k+1) < k*q
            assert precision(s, q, set(range(k+1)), 0) == k+1
            count += 1
    print("Sharp polygon and endpoint pairs:", count)


@lru_cache(maxsize=5000)
def brute(s, a, m, tests):
    period = lcm(m, *tests)
    offsets = [v for v in range(0, period, m) if
               all(s*min((a+v) % q, (-a-v) % q) <= q for q in tests)]
    result = []
    for p in tests:
        ds = {min(v % p, -v % p) for v in offsets}
        ds = {d for d in ds if s*d <= p}
        ks = [k for k in range(1, p+1)
              if all(s*d + s*abs(a) <= p for d in ds)
              and (len(ds) <= k or all((s*(k+1)-1)*d < k*p for d in ds))]
        result.append((ds, min(ks, default=None)))
    return result


def verify(s, a, m, tests):
    intervals = {}
    for i, (row, tables) in enumerate(scan(s, tests, a, m)):
        for j, (ds, k) in enumerate(brute(s, a, m, tests[:i+1])):
            p = tests[j]
            assert ds == magnitudes(s, p, row, tables)
            assert k == precision(s, p, ds, a)
            if k is not None:
                intervals[j, i] = Fraction(s*k, s*k-1)

    # Exhaust all disjoint families, starting with the next possible pair.
    def products(at):
        yield Fraction(1)
        for (left, right), value in intervals.items():
            if left >= at:
                for rest in products(right+1):
                    yield value*rest

    score, path = optimal(s, tests, a, m)
    assert score == max(products(0))
    last, check = 0, Fraction(1)
    for item in path:
        assert last < item.test <= item.end
        left, right = tests.index(item.test), tests.index(item.end)
        assert intervals[left, right] == item.gain(s)
        check *= item.gain(s)
        last = item.end
    assert score == check
    return len(tests)*(len(tests)+1)//2


def families():
    count = total = 0
    for s in (3, 4, 5):
        for k in range(7):
            for tests in combinations(range(2, 10), k):
                total += verify(s, 0, 1, tests)
                count += 1
    rng = Random(254)
    for _ in range(350):
        a = rng.randrange(-12, 13)
        m = rng.randrange(1, 10)
        s = rng.randrange(3, 9)
        choices = rng.sample([q for q in range(1, 23) if 27720 % q == 0], 7)
        tests = tuple(sorted(q for q in choices if s*min(a % q, -a % q) <= q))
        total += verify(s, a, m, tests)
        count += 1
    print("Enumeration matched", count, "schedules and", total, "intervals")
    value, path = optimal(3, (2, 4, 7, 28))
    assert value == Fraction(27, 8) and path[-1].choices == 2
    print("At 2, 4, 7, 28 the maximum gain is", value)
    print("Selected intervals:", [(t.test, t.end) for t in path])


if __name__ == "__main__":
    circles()
    polygons()
    families()
