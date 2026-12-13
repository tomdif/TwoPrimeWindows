#!/usr/bin/env python3
"""Independent finite checks for the block lemma and the explicit schedule.

Only integer inequalities and literal remainders are used. The infinite
recognition theorem and the asymptotic counts are in OPTIMAL_SAMPLING.md.
"""
from math import factorial


def passes(a, modulus, s):
    b = a % modulus
    return s * min(b, modulus - b) <= modulus


def ratio(s, d):
    return 1 + (s ** d - 1) // (s - 1)


def lists(s, n):
    """Yield (k, A, Q, join, block) through the nth block."""
    if s < 3 or n < 0:
        raise ValueError("need s >= 3 and n >= 0")
    c = (s - 1).bit_length()
    old = 1
    for k in range(1, n + 1):
        w, h = (k.bit_length(), c * k) if k & (k - 1) == 0 else (1, c + 1)
        a = 2 ** c * s * w * old
        q = a * ratio(s, k)
        join = [a // (2 ** i) for i in range(h + 1)]
        block = [q // (s ** i) for i in range(k)]
        yield k, a, q, join, block
        old = q


def check_lifts():
    count = states = 0
    for s in range(3, 12):
        for d in range(1, 10):
            if s ** d > 60000:
                break
            r = ratio(s, d)
            # Includes multiples with a nonzero residue very close to A/s^d.
            for a in (s ** (d - 1), 2 * s ** d, (3 * s + 1) * s ** (d - 1)):
                q = r * a
                probes = tuple(q // (s ** i) for i in range(d))
                assert all(q == m * s ** i for i, m in enumerate(probes))
                limit = (a - 1) // s ** d
                for z in range(-limit, limit + 1):
                    allowed = [i for i in range(r)
                               if all(passes(z + a * i, m, s) for m in probes)]
                    assert allowed == [0], (s, d, a, z, allowed)
                    count += r
                    states += 1
    print("block lemma, small starting residues", states, "candidate lifts", count)
    a, probes = 54, (756, 252, 84)
    survivors = [b for b in range(1, 756, a)
                 if all(passes(b, m, 3) for m in probes)]
    assert survivors == [1]
    # A strict starting inequality really matters at the ternary boundary.
    # At A=9, d=2, the seed 1 equals A/3^d. Its second lift 10 also passes.
    vals = [b for b in range(1, 45, 9) if all(passes(b, m, 3) for m in (45, 15))]
    assert vals == [1, 10], vals
    print("ternary boundary, A=9 d=2 a=1", vals)


def check_schedule():
    for s in (3, 4, 5, 6, 7, 8, 9, 10, 17, 31):
        c = (s - 1).bit_length()
        totals = []
        old, seen = [1], set()
        for k, a, q, join, block in lists(s, 64):
            assert all(m * 2 ** i == a for i, m in enumerate(join))
            assert all(m * s ** i == q for i, m in enumerate(block))
            assert all(m % factorial(k.bit_length()) == 0 for m in join + block)
            assert len(block) == k and min(block) > a > old[-1]
            assert q == (2 + sum(s ** i for i in range(1, k))) * a
            if k >= 2:
                assert 2 * min(join) <= s * old[-1]
            if k & (k - 1) == 0:
                assert s ** k <= 2 ** (len(join) - 1)
            if k >= 6:
                assert min(join) > old[k-3]
            seen.update(join + block)
            old.append(q)
            assert k*(k+1)//2 <= len(seen) <= k*(k+1)//2 + (3*c+2)*k
            if k in (4, 16, 64):
                totals.append((k, len(seen), q.bit_length()))
        print("s", s, "(block, distinct through lists, bit length of Q)", totals)


def check_packing():
    # Finite version of the disjoint-box step. Integer shifts of side
    # floor(q/s)+1-|a| have differences bounded by floor(q/s)-|a|.
    trials = 0
    for s in range(3, 9):
        for a in range(-2, 3):
            for moduli in ((19, 23), (21, 24, 33), (25, 35, 49), (33, 55, 81)):
                radii = [q // s - abs(a) for q in moduli]
                for step in range(1, 25):
                    # Find the first overlap of the zero box with a translate.
                    hits = []
                    for k in range(1, 400):
                        b = k * step
                        if all(min(b % q, (-b) % q) <= n
                               for q, n in zip(moduli, radii)):
                            hits.append(b)
                            assert all(passes(a + b, q, s) and passes(a - b, q, s)
                                       for q in moduli)
                            break
                    cap = volume = 1
                    for q, r in zip(moduli, radii):
                        cap *= q
                        volume *= 1 + r
                    # Translates 0,...,(k-1)*step are disjoint.
                    assert (k if hits else k + 1) * volume <= cap
                    trials += 1
    print("finite box packing trials", trials)


if __name__ == "__main__":
    check_lifts()
    check_schedule()
    check_packing()
