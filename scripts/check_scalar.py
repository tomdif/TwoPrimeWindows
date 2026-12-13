#!/usr/bin/env python3
"""Independent finite tests of the scalar leading-cost theorem."""
from fractions import Fraction
from functools import lru_cache
from itertools import product

from scalar import choose, distance, rate, round_pairs


def compare_duals():
    """Minimum over integer multipliers versus testing every character."""
    count = 0
    for q in range(1, 11):
        pts = list(product(range(q), repeat=2))
        freq = {x: [distance(i*x[0] + j*x[1], q) for i, j in pts] for x in pts}
        for x in pts:
            mult = {}
            for a in range(q):
                y = (a*x[0] % q, a*x[1] % q)
                mult[y] = min(mult.get(y, q), distance(a, q))
            for y in pts:
                need = 0
                for u, v in zip(freq[x], freq[y]):
                    if not u and v:
                        need = q
                        break
                    if u:
                        need = max(need, (v + u - 1) // u)
                assert need == mult.get(y, q)
                count += 1
    print("Two-dimensional character comparisons, q = 1 through 10:", count)


@lru_cache(maxsize=10000)
def extremes(x, q, h, b):
    """Enumerate both signed factors modulo q, independently of the weights."""
    values = []
    for u in range(b + 1):
        if any((u*v - h)*x % q == 0 for v in range(-b, b + 1)):
            values.append(distance(u*x, q))
    return min(values), max(values)


def inspect(p, q, steps, b, prefixes):
    positions = choose(p, q, steps, prefixes, b)
    keep = set(positions)
    assert sorted(keep) == positions and keep <= set(range(len(steps)))
    if prefixes:
        c = max(rate(min(steps), h) for h in set(steps))
        assert len(keep) <= c*b*b/3 + 11
    else:
        assert 3*len(keep) <= 2*b*(b + 1) + 27
    inside = outside = 0
    x = p % q
    for j, a in enumerate(steps):
        lo, hi = extremes(x, q, a, b)
        if j in keep:
            inside += lo
        else:
            outside += hi
        if prefixes or j == len(steps) - 1:
            assert 3*inside > q or 3*outside < q, (p, q, steps, j, positions)
        x = x*a % q
    return len(keep)


def rounding():
    """All coefficient patterns on mixed slopes, with repeated slopes as well."""
    count = 0
    for slopes in ((2, 2, 2, 2, 2), (3, 2, 3, 5, 2), (7, 3, 5, 2, 4)):
        w = []
        for h, size in zip(slopes, (1, 7, 2, 5, 3)):
            w.extend((size, h*size))
        for pattern in product(range(5), repeat=len(slopes)):
            p = {2*i: Fraction(k, 4) for i, k in enumerate(pattern)}
            keep = round_pairs(p, w)
            assert keep <= set(p) and len(keep) <= sum(p.values()) + 2
            for shift in (0, 1):
                assert sum(w[j + shift] for j in keep) >= sum(
                    p[j] * w[j + shift] for j in p
                )
            count += 1
    print("Two simultaneous rounding requirements verified:", count)


def finite():
    count = 0
    for n in range(1, 5):
        for steps in product(range(2, 6), repeat=n):
            for q in range(1, 11):
                for p in range(q):
                    for prefixes in (False, True):
                        inspect(p, q, steps, 5, prefixes)
                        count += 1
    print("Constructed masks for multipliers 2 to 5, lengths 1 to 4:", count)


def subset_totals(values):
    out = [0]
    for a in values:
        out += [s + a for s in out]
    return out


def obstruction():
    """Build actual adverse choices and check every possible correction."""
    rejected = answers = 0
    for b in range(5, 11):
        for h in range(2, b + 1):
            for low in range(2, h + 1):
                for length in range(3):
                    steps = ([low]*length + [h, b, b])*2
                    size = h * low**length
                    q = size*b*b - 1
                    x = 1
                    gain, loss = [], []
                    for a in steps:
                        nxt = a*x % q
                        gain.append(min(x, nxt))
                        loss.append(max(x, nxt))
                        x = nxt
                    assert x == 1
                    gs = subset_totals(gain)
                    ls = subset_totals(loss)
                    full = len(gs) - 1
                    for mask, g in enumerate(gs):
                        remaining = full ^ mask
                        if 3*(g + size*b) > q or 3*ls[remaining] < q:
                            continue
                        rejected += 1
                        outside = 0
                        while 3*outside < q:
                            bit = remaining & -remaining
                            outside += ls[bit]
                            remaining ^= bit
                        target = outside + g
                        correction = mask
                        while True:
                            assert 3*distance(target - gs[correction], q) >= q
                            answers += 1
                            if not correction:
                                break
                            correction = (correction - 1) & mask
    print("Two-period masks rejected by the obstruction:", rejected)
    print("Individual corrections tested against the chosen targets:", answers)


def periodic():
    """Use the full horizon from the lower-bound proof."""
    print("b, minimum, maximizer, coefficient of b^2, length, selected, upper bound")
    for b in (13, 31, 82, 127):
        for low, h in [(2, 5), (3, 5), (2, b), (b, b)]:
            length = 0
            while low**length < b*b:
                length += 1
            period = [low]*length + [h, b, b]
            q = h * low**length * b*b - 1
            repeats = b*b
            steps = period*repeats
            size = inspect(1, q, steps, b, True)
            c = max(rate(low, i) for i in set(steps))
            assert rate(low, h) == c
            bound = c*b*b/3 + 11
            assert c*b*b/3 - 39 <= size
            print(b, low, h, c/3, len(steps), size, bound.numerator // bound.denominator)
    for b in range(5, 260):
        prices = [rate(2, h) for h in range(2, b+1)]
        assert max(prices) == Fraction(35, 16)
        assert prices.index(max(prices)) == 3
        assert (b*b*3 > 32*b+2304) == (b >= 34)
    print("All checks passed.")


if __name__ == "__main__":
    compare_duals()
    rounding()
    finite()
    obstruction()
    periodic()
