#!/usr/bin/env python3
"""Exact checks for CUTS.md. No floating point or third-party libraries."""

from itertools import combinations
from math import comb, factorial, gcd


def ceil_log_2_ratio(a, b):
    """Least nonnegative t for which a <= b*2**t."""
    assert a > b > 0
    return ((a - 1) // b).bit_length()


def blocks(s, n):
    b = (s - 1).bit_length()
    previous = 2
    for k in range(1, n + 1):
        j = k.bit_length() - 1
        d = k - (1 << j) + 1
        w = j + 1 if k == 1 << j else 1
        h = b + ceil_log_2_ratio(s * w, s - 1)
        a = 2 ** b * s * w * previous
        p = (1 + (s ** d - 1) // (s - 1)) * a
        join = [a // 2 ** i for i in range(h, -1, -1)]
        main = [p // s ** i for i in range(d - 1, -1, -1)]
        yield k, previous, w, a, p, join, main
        previous = p


def schedule_check():
    total = n_tests = 0
    for s in range(3, 22):
        count = 1
        last_a = last_d = 1
        for k, old, w, a, p, join, main in blocks(s, 130):
            d, h = len(main), len(join) - 1
            j = k.bit_length() - 1
            assert 2 * join[0] > (s - 1) * old
            assert join[0] <= (s - 1) * old
            assert join[0] * 2 ** h == a and main[0] * s ** (d - 1) == p
            assert (s * w <= (s - 1) * 2 ** (h - (s - 1).bit_length()))
            new = join + main
            assert old < new[0] and sorted(set(new)) == new
            assert p == new[-1] and p % old == a % old == 0
            assert all(p % q == 0 and q % factorial(j + 1) == 0 for q in new)
            assert a >= s * last_a and d <= last_d + 1
            assert (k == 1 << j) == (d == 1)
            # Count the off-chain tests from the literal set, not the list labels.
            chain = {p}
            x = p
            while x % s == 0 and x // s > old:
                x //= s
                chain.add(x)
            e = len(set(new) - chain)
            r, v = p // old, 0
            while r % s == 0:
                r //= s
                v += 1
            assert v + 1 <= s ** e
            count += len(new)
            # Exact comparison with the leading count.
            assert p < s ** count and p * s ** ((2 * (s - 1).bit_length() + 6) * k) > s ** count
            last_a, last_d = a, d
            total += 1
            n_tests += len(new)
    return total, n_tests


def passes(z, q, s):
    return s * min(z % q, (-z) % q) <= q


def difference_check():
    n_pairs = n_grid = 0
    for s in range(3, 13):
        for d in range(1, 4 * s + 1):
            for v in range(1, 10):
                shifts = [d * s ** i for i in range(v + 1)]
                for x, y in combinations(shifts, 2):
                    for a in range(d // s + 1):
                        assert all(passes(a + y - x, q, s) for q in shifts)
                        n_pairs += 1
        # Check the spare room from common factors independently of the shifts.
        for q in range(1, 100):
            for d in range(1, 60):
                g = gcd(q, d)
                for z in range(0, q, g):
                    if s * min(z, q - z) < q:
                        assert s * min(z, q - z) + g <= q
                        n_grid += 1
    return n_pairs, n_grid

def detected(k, u, n):
    """The oriented forbidden interval [1/3, 2/3) on the n-grid."""
    return n <= 3 * (k * u % n) < 2 * n


def unrestricted():
    # At least one multiplier is a unit, to see k=27. Multiplying all
    # coefficients by its inverse permutes the nonzero lifts. Fix u=1.
    n = 81
    misses = [sum(1 << (k - 1) for k in range(1, n) if not detected(k, u, n))
              for u in range(1, n)]
    count = 0
    for w, x, y, z in combinations(misses[1:], 4):
        assert misses[0] & w & x & y & z
        count += 1
    assert count == comb(79, 4)
    witness = (1, 41, 20, 8, 35, 50)
    assert all(any(detected(k, u, n) for u in witness) for k in range(1, n))
    return count, witness


def covers(uncovered, masks, budget):
    """Exact set cover. Every cover includes a mask seeing the chosen bit."""
    if not uncovered:
        return True
    if not budget:
        return False
    if budget == 1:
        return any(m & uncovered == uncovered for m in masks)
    pivot = uncovered & -uncovered
    return any(covers(uncovered & ~m, masks, budget - 1) for m in masks if m & pivot)


WITNESSES = (
    (2,),
    (2, 5),
    (5, 2, 14),
    (14, 47, 62),
    (41, 14, 141, 197),
    (122, 425, 141, 521),
)


def fixed_chain(v, witness):
    n = 3 ** v
    candidates = [k for k in range(1, n)
                  if not any(detected(k, 3 ** i, n) for i in range(v))]
    ternary = [sum(2 * 3 ** i for i in range(v) if a & (1 << i))
               for a in range(1, 2 ** v)]
    assert candidates == ternary
    assert all(any(detected(k, u, n) for u in witness) for k in candidates)
    masks = sorted({sum(1 << i for i, k in enumerate(candidates) if detected(k, u, n))
                    for u in range(1, n)})
    assert not covers((1 << len(candidates)) - 1, masks, len(witness) - 1)
    print(v, n, len(candidates), len(witness), witness)


def stage_check():
    # Six finite choices of v. The implication in the note uses an
    # asymptotic hypothesis, which is not assumed by this test.
    p = 2
    stages = cuts = readings = lifts = 0
    for j, witness in enumerate(WITNESSES, 1):
        length, v = 2 ** j, j
        n, t = 3 ** v, len(witness)
        f = j * 3 ** (v + 1)
        for u in witness:
            f *= u
        h = (f - 1).bit_length() - 1
        initial = p
        prep = ([2 ** i * p for i in range(1, h + 1)]
                + [2 ** i * f * p for i in range(h + 1)])
        assert prep == sorted(set(prep)) and prep[0] > p
        assert 2 ** h < f <= 2 ** (h + 1) and 2 ** h >= n
        a = p = prep[-1]
        assert all(a % q == 0 and q % initial == 0 for q in prep)
        assert a % factorial(j) == 0
        readings += len(prep)
        cuts += 1
        for step in range(1, length + 1):
            r = (step + t - 1) // t
            if (step - 1) % t == 0:
                end = n * p
                weights = [3 ** i for i in range(v)] + list(witness)
                assert len(set(weights)) == t + v
                qs = [end // u for u in weights]
                assert all(q > p and q % initial == 0 and end % q == 0 for q in qs)
                assert all(q * u == end for q, u in zip(qs, weights))
                if step == 1:
                    # With strict avoidance the endpoints themselves fail.
                    for z in {0, 1, -1, a // n - 1, 1 - a // n}:
                        for k in range(n):
                            passed = all(3 * min((z + k * p) % q, (-z - k * p) % q) < q
                                         for q in qs)
                            assert passed == (k == 0)
                            lifts += 1
                p = end
                readings += len(qs)
                cuts += 1
            d = r * v + 1
            assert p % (3 ** (d - 1) * a) == 0
            end = ((3 ** d + 1) // 2) * p
            first = end // (3 ** (d - 1))
            assert 3 * p < 2 * first and first <= 2 * p
            assert first % a == 0 and first * 3 ** (d - 1) == end
            p = end
            readings += d
            cuts += 1
        assert (p // initial) ** (2 * t) >= 3 ** (v * length * length)
        stages += 1
    return stages, cuts, readings, lifts


def main():
    if not __debug__:
        raise RuntimeError("run without -O to enable the exact assertions")
    print("schedule blocks and new tests:", *schedule_check())
    print("forward differences and grid checks:", *difference_check())
    print("modulus 81, normalized five-sets checked and six-set witness:", *unrestricted())
    print("finite stages, cuts, tests, signed lifts:", *stage_check())
    print("v modulus nonzero_words minimum_extras witness")
    for v, witness in enumerate(WITNESSES, 1):
        fixed_chain(v, witness)


if __name__ == "__main__":
    main()
