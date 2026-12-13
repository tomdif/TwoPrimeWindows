#!/usr/bin/env python3
"""Independent rational checks of the coefficient spectrum and its inverse."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache

from spectrum import candidates, closest, common_reading, joint_gap, key, spacing


@lru_cache(maxsize=60000)
def extra(low, h):
    return Q(low*(h-2), (low-1)*h*(h+1) + low)


def prices(b, low, h):
    f = Q(2*b*(b-1)*(low-1) + b, 3*(low-1))
    g = (2 + extra(low, h))*b*b/3
    return f, g


def possible(b):
    # Scan all proposed minima and winners. Compare directly with the
    # other two steps which must also occur in the allowed set.
    return {(l, h) for h in range(3, b+1) for l in range(2, h+1)
            if extra(l, h) >= max(extra(l, l), extra(l, b))}


def catalogue(limit=240):
    rates = defaultdict(list)
    print("Cap, least positive rate difference, a closest pair")
    for h in range(3, limit+1):
        for low in range(2, h+1):
            if extra(low, h) >= extra(low, low):
                rates[extra(low, h)].append((low, h))
        ordered = sorted(rates)
        gap = min(v-u for u, v in zip(ordered, ordered[1:]))
        assert gap == spacing(h)
        a, b = closest(h)
        assert a in rates[extra(*a)] and b in rates[extra(*b)]
        assert extra(*a) - extra(*b) == gap
        if h in (3, 4, 5, 6, 11, 12, 13, 15, 16, 48, 49, 50, 51, 100, limit):
            print(h, gap, (a, b))
    entries = sum(map(len, rates.values()))
    print("Pairs and distinct rates through cap", limit, entries, len(rates))
    print("Equal excess rates")
    for r, group in sorted(rates.items(), reverse=True):
        assert len({key(p) for p in group}) == 1
        if len(group) > 1:
            print(r, sorted(group))
    assert len({key(p) for group in rates.values() for p in group}) == len(rates)


def actual_sets():
    total = 0
    for b in range(5, 15):
        reached = set()
        for mask in range(1 << (b-2)):
            letters = [i+2 for i in range(b-2) if mask & (1 << i)] + [b]
            low = min(letters)
            best = max(extra(low, i) for i in letters)
            reached.update((low, i) for i in letters if extra(low, i) == best)
            total += 1
        assert reached == possible(b)
    print("Multiplier sets enumerated for b from 5 through 14:", total)


def decode():
    tests = 0
    for b in (*range(5, 15), 17, 23, 31, 49, 60, 100):
        rows = {p: prices(b, *p) for p in possible(b)}
        trials = {(0, None, b), (b*b, None, b)}
        for (l, h), (f, g) in rows.items():
            trials.update([(g-11, None, b), (g+11, None, b),
                           (g, f-7, h), (g, f+13, b), (g, f, h)])
        for y, x, t in sorted(trials, key=lambda u: (u[0], u[1] is None, u[1], u[2])):
            valid = sorted(p for p, (f, g) in rows.items() if p[1] <= t and
                           abs(y-g) <= 11 and (x is None or f-7 < x <= f+13))
            answer = candidates(b, y, x, t)
            assert answer == valid, (b, y, x, t, answer, valid)
            assert len(answer) <= 66
            tests += 1
    print("Interval queries compared with exhaustive scans:", tests)


def joint():
    # Compare all admissible intervals in order of their prefix centers.
    # The first overlap for different (minimum, rate) classes is the
    # first cap for which both readings can become ambiguous.
    print("Maximum, first ambiguous cap for H, first for both readings")
    for b in (666, 1000, 5000, 10000):
        index = ([(l, h) for l in range(2, 5) for h in range(max(3, l), 10)
                  if extra(l, h) >= extra(l, l)]
                 + [(2, k) for k in range(10, b+1)]
                 + [(k, k) for k in range(5, b+1)])
        assert len(index) == len(set(index))
        rows = sorted((prices(b, *p)[1], prices(b, *p)[0], p) for p in index)
        first = together = b+1
        for j, (y, x, p) in enumerate(rows):
            i = j - 1
            while i >= 0 and y - rows[i][0] <= 22:
                z, w, q = rows[i]
                level = max(p[1], q[1])
                if y != z:
                    first = min(first, level)
                if (y != z or w != x) and abs(x-w) < 20:
                    together = min(together, level)
                i -= 1
        assert first == next(t for t in range(3, b+1) if b*b*spacing(t) <= 66)
        assert together == next(t for t in range(9, b+1) if b*b*joint_gap(t) <= 66)
        print(b, first, together)


def list_bound():
    print("Maximum, F observation, H observation, first and last minimum, list size")
    for b in (5000, 5001, 5002, 10000, 10**18, 10**100):
        x, y = common_reading(b)
        pairs = candidates(b, y, x)
        assert len(pairs) == 66 and pairs == candidates(b, y)
        assert pairs == [(l, l) for l in range(pairs[0][0], pairs[0][0]+66)]
        for p in pairs:
            f, g = prices(b, *p)
            assert f-7 < x <= f+13 and abs(g-y) <= 11
        if b < 10**30:
            print(b, x, y, pairs[0][0], pairs[-1][0], len(pairs))
    print("The 101-digit maximum also returned exactly 66 pairs.")


if __name__ == "__main__":
    catalogue()
    actual_sets()
    decode()
    joint()
    list_bound()
    print("All checks passed.")
