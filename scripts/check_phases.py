#!/usr/bin/env python3
"""Exact phase, width and count checks independent of the proofs."""
from fractions import Fraction
from functools import lru_cache, reduce
from itertools import combinations, combinations_with_replacement, permutations, product
from math import gcd, lcm, prod
from operator import and_

from phases import cycle_count, cycle_parts, graph, largest, order, realize, shortest


@lru_cache(None)
def masks(q, d, period):
    """A bit in position t means t belongs to this cyclic translate."""
    return tuple(sum(1 << t for t in range(period) if (t-a) % q < d)
                 for a in range(q))


def direct(windows, binary):
    period = lcm(*(q for q, _ in windows))
    rows = [masks(q, d, period) for q, d in windows]
    if binary:
        rows = [m[:2] for m in rows]
    else:
        # A simultaneous rotation fixes the first start at zero.
        rows[0] = rows[0][:1]
    first = None
    for a in product(*rows):
        n = bin(reduce(and_, a)).count("1")
        if first is None:
            first = n
        if n != first:
            return False
    assert first == period * prod(Fraction(d, q) for q, d in windows)
    return True


def family_check():
    blocks = [(q, d) for q in range(2, 13) if 60 % q == 0 for d in range(1, q)]
    bad = set()
    for k in range(2, 5):
        total = flat = 0
        for win in combinations_with_replacement(blocks, k):
            total += 1
            ok = direct(win, True)
            assert ok == direct(win, False)
            if ok:
                flat += 1
            else:
                bad.add(win)
            cycle = shortest(graph(win))
            assert bool(cycle) == (not ok)
            if cycle:
                picked = tuple(win[j] for j in sorted(cycle))
                assert picked in bad
                assert not any(sub in bad for m in range(2, len(cycle))
                               for sub in combinations(win, m))
        print("windows", k, "families", total, "invariant", flat)


@lru_cache(None)
def support(n):
    return frozenset(i for i in range(2, n+1) if n % i == 0
                     and all(i % j for j in range(2, i)))


def pattern(den):
    sets = list(map(support, den))
    new = [row-sets[i-1] for i, row in enumerate(sets)]
    return (all(new) and sum(map(len, new)) == len(set.union(set(), *sets))
            and all(sets[i] <= new[i] | new[i-1] for i in range(len(sets)))
            and all(not x & y for x, y in combinations(new, 2)))


def brute_widths(den):
    """Enumerate the actual periods dividing the proposed minimum."""
    n = prod(den)
    periods = [[q for q in range(d, n+1, d) if n % q == 0] for d in den]
    for qs in product(*periods):
        if lcm(*qs) != n:
            continue
        # Check for exactly one cycle with no chords, without graph().
        nxt = []
        for i, q in enumerate(qs):
            js = [j for j, r in enumerate(qs)
                  if i != j and (q // den[i]) % gcd(q, r)]
            if len(js) != 1:
                break
            nxt.append(js[0])
        if len(nxt) == len(den):
            path = set()
            i = 0
            while i not in path:
                path.add(i)
                i = nxt[i]
            if len(path) == len(den) and i == 0:
                return True
    return False

def inverse_check():
    total = feasible = period_tests = 0
    for k in (3, 4, 5):
        for den in combinations_with_replacement(range(2, 13), k):
            total += 1
            ind = order(den)
            ok = any(pattern((den[0],)+t) for t in permutations(den[1:]))
            assert bool(ind) == ok, den
            if prod(den) <= 150 and k <= 4:
                assert brute_widths(den) == ok, den
                period_tests += 1
            if not ind:
                continue
            feasible += 1
            assert pattern([den[i] for i in ind])
            for a in [1, -1]:
                w = [Fraction(a % d, d) for d in den]
                win = realize(w, ind)
                assert lcm(*(q for q, _ in win)) == prod(den)
                assert all(Fraction(d, q) == x for (q, d), x in zip(win, w))
                assert len(shortest(graph(win))) == k
    print("width lists", total, "feasible", feasible, "period enumerations", period_tests)


def trace_check():
    count = 0
    for den in [(2, 3, 5), (3, 5, 7), (6, 10, 15), (4, 10, 21),
                (6, 5, 7, 2), (2, 3, 5, 7)]:
        for r in product(*[sorted({1, d-1}) for d in den]):
            widths = [Fraction(a, d) for a, d in zip(r, den)]
            win = realize(widths, tuple(range(len(widths))))
            for k in range(-7, 13):
                starts = [(k+i)**3 - i for i in range(len(win))]
                expected = sum(all((t-z) % q < d for z, (q, d) in zip(starts, win))
                               for t in range(prod(den)))
                assert cycle_count(widths, starts) == expected
                count += 1
    print("cycle counts vs direct enumeration", count)


def large_slide():
    primes = (101, 103, 107, 109)
    w = [Fraction(1, p) for p in primes]
    win = realize(w, tuple(range(4)))
    period = prod(primes)
    # Keep the second block fixed, scan only its active slots.
    q1, d1 = win[1]
    times = [t+x for t in range(0, period, q1) for x in range(d1)
             if all((t+x) % q < d for q, d in win[2:])]
    m = min(cycle_parts(primes))
    assert len(times) == m
    q0, d0 = win[0]
    for h in range(m+1):
        assert [t for t in times if (t-h) % q0 < d0] == list(range(h, m))
        assert cycle_count(w, [h, 0, 0, 0]) == m-h
    print("period", period, "counts from 0 through", m)

def graph_check():
    """Test the four-copy reduction on every labelled graph on three vertices."""
    vertices = list(range(3))
    pairs = list(combinations(vertices, 2))
    primes = [x for x in range(2, 300) if support(x) == {x}]
    # primes are used once per vertex or per edge, as in the reduction.
    for bits in product((0, 1), repeat=len(pairs)):
        edges = {e for e, flag in zip(pairs, bits) if flag}
        alpha = max(len(u) for n in range(4) for u in combinations(vertices, n)
                    if not any(e in edges for e in combinations(u, 2)))
        den = primes[:12]
        factors = iter(primes[12:])
        for i, j in combinations(range(12), 2):
            if (i//4, j//4) in edges:
                p = next(factors)
                den[i] *= p
                den[j] *= p
        ind = largest(den)
        assert len(ind) == 4*alpha
        win = realize([Fraction(1, d) for d in den], ind)
        assert len(shortest(graph(win))) == len(ind)
    print("four-copy reduction on 8 labelled graphs")


if __name__ == "__main__":
    family_check()
    inverse_check()
    trace_check()
    large_slide()
    graph_check()
