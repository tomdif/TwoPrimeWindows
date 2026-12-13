#!/usr/bin/env python3
"""Independent finite checks for the two-chain construction."""

from math import factorial, lcm
from random import Random

import paired


def missed(s, modulus, k, factors):
    """Strict negative readings for every listed factor."""
    for f in factors:
        r = f * k % modulus
        if s * min(r, modulus - r) >= modulus:
            return False
    return True


def probe_checks():
    cases = positions = 0
    for s in range(3, 11):
        for d in range(2, 7):
            big, v, w, u = paired.parameters(s, d)
            m = w - big
            c = (2 * m - 1).bit_length()
            if 2 ** c > big or big * u > 400000:
                continue
            assert w + 1 == (s - 1) * u and m % s == 2
            first = [s ** j for j in range(d)]
            tests = first + [big, v] + [2 ** j for j in range(1, c + 1)]
            pair = tests + [w * f for f in first] + [2 * w]
            for n, probes in [(v, first), (w, tests), (big * u, pair)]:
                # Test each possible index, including the extremal signed
                # errors one numerator unit inside the sufficient bound.
                bound = big if n == v else w + 1
                for den, b in [(1, 0), (bound + 1, 1), (bound + 1, -1)]:
                    survivors = [k for k in range(n)
                                 if missed(s, den * n, k * den + b, probes)]
                    assert survivors == [0], (s, d, n, den, b, survivors[:4])
                    cases += 1
                    positions += n
    return cases, positions


def guard_checks():
    # Omitting V fails at every tested ternary length starting at three.
    for d in range(3, 101):
        big, v, w, u = paired.parameters(3, d)
        n = big * u
        probes = [3 ** i for i in range(d + 1)] + [2, 4]
        probes += [w * 3 ** i for i in range(d)] + [2 * w]
        assert v == u - 1 and v * w == n + 1
        assert missed(3, n, v, probes)
        assert not missed(3, n, v, probes + [v])
    return 98


def direct(s, cycles):
    """Build from scratch by division, retaining every cut endpoint."""
    m = 2 * s * (s - 3) + 2
    c = 0
    while 2 ** c < 2 * m:
        c += 1
    ell = 0
    while 2 ** ell < s:
        ell += 1
    p = s ** c
    yield [p], p, 1
    for i in range(cycles):
        f = 2 * (i + 1)
        t = 0
        while 2 ** (t + 1) < f:
            t += 1
        h = ell * c + i
        init = [p * 2 ** j for j in range(1, t + 1)]
        init += [p * f * 2 ** j for j in range(h + 1)]
        p = init[-1]
        yield init, p, factorial(i)
        for j in range(2 ** i):
            d = c * 2 ** j
            powers = [s ** r for r in range(d)]
            v = 1 + sum(powers)
            w = s ** d + m
            u = sum(powers) + 2 * (s - 2)
            assert p % (s ** d * 2 ** c * factorial(i + 1)) == 0
            first = powers + [s ** d, v] + [2 ** z for z in range(c + 1)]
            both = first + [w * z for z in powers] + [2 * w]
            for ratio, probes in [(v, powers), (w, first), (s ** d * u, both)]:
                end = p * ratio
                assert all(end % z == 0 and z < ratio for z in probes)
                assert p < end <= p ** 2
                tests = sorted({end // z for z in probes})
                yield tests, end, factorial(i + 1)
                p = end
            assert p % (s ** (2 * d) * 2 ** c * factorial(i + 1)) == 0


def schedule_checks():
    rng = Random(2089)
    moduli = cuts = comparisons = 0
    for s, cycles in [(3, 4), (4, 3), (5, 3), (6, 2), (7, 2), (8, 2), (9, 1)]:
        actual = list(direct(s, cycles))
        expected = []
        prefix = 1
        for tests, end, divisor in actual:
            assert not expected or expected[-1] < tests[0]
            assert all(q % divisor == 0 and end % q == 0 for q in tests)
            assert end % prefix == 0 and tests[-1] == end
            expected.extend(tests)
            prefix = end
            cuts += 1
        assert expected == list(paired.moduli(s, prefix))
        assert paired.count(s, prefix) == len(expected)
        assert all(y <= s * x for x, y in zip(expected, expected[1:]))
        acc = 0
        common = 1
        for band in paired.bands(s):
            values = list(band.through(band.end))
            assert values == expected[acc:acc + len(values)]
            assert band.size(band.end) == len(values)
            for j, q in enumerate(values):
                assert band.size(q - 1) == j and band.size(q) == j + 1
                assert q <= s ** (paired.depth(s) + acc + j)
                common = lcm(common, q)
                comparisons += 2
            acc += len(values)
            if band.cut:
                assert common == band.end
            if band.end >= prefix:
                break
        assert acc == len(expected)
        for j in rng.sample(range(acc), min(80, acc)):
            q = expected[j]
            assert paired.count(s, q - 1) == j and paired.count(s, q) == j + 1
            comparisons += 2
        moduli += acc
    return moduli, cuts, comparisons


def main():
    cases, tested = probe_checks()
    print(f"grid cases={cases} indices={tested} including signed displacements")
    print(f"ternary counterexamples without V={guard_checks()}")
    n, k, comparisons = schedule_checks()
    print(f"distinct tests={n} certified ends={k} cutoff checks={comparisons}")
    print("base exponent tests surplus")
    for s, exponents in [(3, (10, 100, 1000, 10000, 100000, 1000000)),
                         (4, (1000, 10000)), (5, (1000, 10000))]:
        for e in exponents:
            num = paired.count(s, s ** e)
            assert num <= e + (4 * ((2 * (s - 1).bit_length() + 4) * paired.depth(s) + 11)
                              + 1) * e.bit_length()
            print(s, e, num, num - e)
    print("PASS")


if __name__ == "__main__":
    main()
