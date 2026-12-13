#!/usr/bin/env python3
"""Cross-check recovery with full-period enumeration and interval DP."""
from functools import lru_cache, reduce
from itertools import combinations
from math import gcd, lcm, prod
from random import Random

from recovery import analyze


def misses(s, b, q):
    x = b % q
    return s*x <= q or s*x >= (s-1)*q


@lru_cache(maxsize=20000)
def brute(s, a, m, tests):
    period = lcm(m, *tests)
    shifts = [b-a for b in range(a, period+a, m)
              if all(misses(s, b, q) for q in tests)]
    return period, len(shifts), reduce(gcd, shifts, period)


def verify(s, a, m, tests):
    result = analyze(s, reversed(tests + tests), a, m)
    best = [0]
    seen = set()
    assert len(result.rows) == len(tests)
    for i, row in enumerate(result.rows, 1):
        part = tests[:i]
        q = part[-1]
        total, size, known = brute(s, a, m, part)
        assert (row.period, row.survivors, row.known) == (total, size, known)
        assert row.test == q and row.cut == all(q % r == 0 for r in part)
        current = {p for p in part if known % p == 0}
        assert seen <= current and set(row.recovered) == current - seen
        seen = current
        # Maximize over every possible last interval by dynamic programming.
        scores = [best[j]+1 for j, p in enumerate(part) if p in current]
        best.append(max(scores + [best[-1]]))
        assert len([u for _, u in result.intervals if u <= q]) == best[-1]
    end = 0
    for p, u in result.intervals:
        assert end < p <= u
        assert p in tests and u in tests
        n = tests.index(u) + 1
        assert brute(s, a, m, tests[:n])[2] % p == 0
        end = u
    alternatives = 0
    expected = brute(s, a, m, tests)[2]
    assert result.known == expected
    for p in range(1, 19):
        b = result.witness(p)
        assert (b is None) == (expected % p == 0)
        if b is not None:
            assert (b-a) % m == 0 and (b-a) % p
            assert all(misses(s, b, q) for q in tests)
            alternatives += 1
    return len(tests), alternatives


def small():
    cases = rows = alts = 0
    for s in [3, 4, 5, 7]:
        for a, m in [(0, 1), (-1, 2), (2, 3), (-4, 5)]:
            tests = tuple(q for q in range(2, 11) if misses(s, a, q))
            for k in range(len(tests)+1):
                for part in combinations(tests, k):
                    c, b = verify(s, a, m, part)
                    cases += 1
                    rows += c
                    alts += b
    rng = Random(1487)
    for _ in range(480):
        s = rng.randrange(3, 13)
        a = rng.randrange(-100, 101)
        m = rng.randrange(1, 10)
        tests = tuple(q for q in range(1, 22)
                      if rng.randrange(2) and 27720 % q == 0 and misses(s, a, q))
        c, b = verify(s, a, m, tests)
        cases += 1
        rows += c
        alts += b
    print("Enumeration matched", cases, "schedules,", rows, "rows,", alts, "witnesses")


def independent_tables():
    primes = [p for p in range(101, 1000) if all(p % k for k in range(2, p))][:100]
    result = analyze(3, primes, 1, 2, limit=1000)
    last = result.rows[-1]
    assert last.period == 2 * prod(primes)
    sizes = [2 * (p // 3) + 1 for p in primes]
    assert last.storage == sum(sizes) and last.survivors == prod(sizes)
    assert last.known == 2 and not result.intervals
    for p in primes:
        b = result.witness(p)
        assert (b - 1) % 2 == 0 and (b - 1) % p
        assert all(misses(3, b, q) for q in primes)
    print("Independent prime tables:", len(primes), "tests,", last.storage, "stored rows")
    print("Exact survivor count has", len(str(last.survivors)), "decimal digits")


def examples():
    assert analyze(3, (4, 5), 0, 2).witness(5) is not None
    r = analyze(3, (4, 5, 10), 0, 2)
    assert r.intervals == ((4, 4), (5, 10)) and r.known == 20
    assert not r.rows[-1].cut and r.witness(5) is None
    print("Tests 4, 5, 10 with an even anchor at zero:", r.intervals)
    # Lifts with ratio equal to the base can land on both endpoints.
    t = analyze(3, (3, 9, 27, 81), 0, 1)
    assert not t.intervals and t.known == 1
    for args in [(1, (2,)), (3, (0,)), (3, (2,), 1), (3, (3,), 0, 0),
                 (3, (11,), 0, 1, 2), (3, (5, 7, 35), 0, 1, 6)]:
        try:
            analyze(*args)
        except ValueError:
            continue
        raise AssertionError(args)
    print("Endpoint and invalid-input checks passed")


if __name__ == "__main__":
    examples()
    small()
    independent_tables()
