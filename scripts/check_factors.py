#!/usr/bin/env python3
"""Exact checks for divisor choices revealed after the correction mask."""
from itertools import product

from check_completion import phases, sums, tests, literal


def divisors(a):
    return tuple(i for i in range(1, a + 1) if a % i == 0)


def families(q, initial, steps):
    """x[j] times a divisor of a[j], including the two endpoints."""
    x = phases(q, initial, steps)
    rows = (sorted({(x[j] * u) % q for u in divisors(a)}) for j, a in enumerate(steps))
    return product(*rows)


def viable(q, word, cache):
    """All masks that succeed on this word. Positions are labelled."""
    key = q, word
    if key not in cache:
        tbl = sums(q, word)
        good = {m for m in range(1 << len(word)) if tests(q, tbl, m)[2]}
        if len(word) <= 3:
            assert good == {m for m in range(1 << len(word)) if literal(q, tbl, m)[2]}
        cache[key] = good
    return cache[key]


def optimum(masks):
    return min(bin(w).count("1") for w in masks)


def search(q, initial, steps, cache):
    n = len(steps)
    common = set(range(1 << n))
    fixed = set(common)
    worst = 0
    choices = 0
    for word in families(q, initial, steps):
        choices += 1
        masks = {0}
        for j in range(n):
            valid = viable(q, word[:j + 1], cache)
            masks = {m + bit for m in masks for bit in (0, 1 << j) if m + bit in valid}
        worst = max(worst, optimum(masks))
        fixed.intersection_update(valid)
        common.intersection_update(masks)
    assert common <= fixed
    assert worst <= optimum(common)
    return (worst, optimum(fixed), optimum(common)), sorted(common), choices


def main():
    cache = {}
    counts = [0] * 4
    first = {}
    for n in range(1, 5):
        for steps in product(range(2, 5), repeat=n):
            for q in range(1, 12):
                for initial in range(q):
                    stats, masks, count = search(q, initial, steps, cache)
                    counts[0] += 1
                    counts[1] += count
                    counts[2] += stats[0] < stats[2]
                    counts[3] += stats[1] < stats[2]
                    first.setdefault(stats, (q, initial, steps, masks))
    print("Strict radius 1/3. Test every divisor assignment, including endpoint choices.")
    print("Steps in 2,3,4; lengths 1 to 4; all initial residues modulo 1 through 11.")
    print("Orbits, distinct labelled lists across orbits =", counts[:2])
    print("Extra cost for fixing the positions before the divisors =", counts[2])
    print("Extra cost for requiring all prefixes as well as the final word =", counts[3])
    print("All masks compared to literal subset tests through length 3.")
    print("First examples for each triple (after splitting, before splitting at full length,")
    print("before splitting at all lengths). Each example gives q, initial, steps, valid masks.")
    for stats in sorted(first):
        print(" ", stats, first[stats])
    print("All checks passed.")


if __name__ == "__main__":
    main()
