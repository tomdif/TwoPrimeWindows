#!/usr/bin/env python3
"""Integer certificates and finite audits for the cube-root construction."""


def ratio(s, d):
    """The largest lift used in the construction."""
    return s ** d - (s ** d - 1) // (s - 1)


def tree(s, b, j):
    """Preorder is immaterial. Each level consists of aligned subtrees."""
    m = 2 ** j
    v = b * m
    base, n = s ** b, s ** v
    r, z = ratio(s, v), 1
    assert (s - 1) * r == (s - 2) * n + 1
    forms = []
    for level in range(j + 1):
        size = 2 ** level
        forms.extend(r * z * base ** i for i in range(0, m, size))
        if level < j:
            z *= 1 + (s - 2) * base ** size
            assert z % (s - 1) ** (level + 1) == 0
    ell = (base - 1).bit_length()
    forms.extend(r * z * 2 ** i for i in range(1, ell + 1))
    w = r * z * 2 ** ell
    assert len(forms) == 2 * m - 1 + ell
    assert all(n * w % u == 0 and u <= w for u in forms)
    assert w <= 2 * n ** 2 * (s - 1) ** j
    return forms, w


def detects(s, n, k, u):
    return n <= s * (k * u % n) < (s - 1) * n


def detector_checks():
    n_examples = n_words = n_full = 0
    for s in (3, 4, 5, 6, 7, 10, 12, 19):
        for j in range(5):
            for b in range(1, 19 // 2 ** j + 1):
                v = b * 2 ** j
                n = s ** v
                forms, _ = tree(s, b, j)
                n_examples += 1
                if v <= 13 or (s == 3 and v <= 18):
                    words = [0]
                    for i in range(v):
                        words += [k + (s - 1) * s ** i for k in words]
                    for k in words[1:]:
                        assert any(detects(s, n, k, u) for u in forms)
                    n_words += len(words) - 1
                if n <= 40000:
                    chain = [s ** i for i in range(v)]
                    for k in range(1, n):
                        assert any(detects(s, n, k, u) for u in chain + forms)
                    n_full += n - 1
    return n_examples, n_words, n_full


def lift_checks():
    count = 0
    for s in range(3, 16):
        for d in range(1, 10):
            n, r = s ** d, ratio(s, d)
            if n > 24000:
                break
            for a in (-3, -2, -1, 0, 1, 2, 3):
                # A exceeds 3n and has the factor s^(d-1).
                base = 3 * n + s ** (d - 1)
                p = r * base
                qs = [p // s ** i for i in range(d)]
                for k in range(r):
                    y = a + base * k
                    accepted = all(s * min(y % q, (-y) % q) <= q for q in qs)
                    assert accepted == (k == 0)
                    count += 1
    return count

def stage(s, j, p, audit=True):
    """Yield the actual ordered groups of new tests, with a cut at each end."""
    b = 2 ** j
    v = b * b
    n, base = s ** v, s ** b
    ell = (base - 1).bit_length()
    h = ell + j + 3
    f = s * j * (s - 1) ** j
    t = (f - 1).bit_length() - 1
    assert 0 < t <= h and 2 ** t < f <= 2 ** (t + 1)
    assert p % (n * n) == 0
    prep = [2 ** i * p for i in range(1, t + 1)]
    prep += [2 ** i * f * p for i in range(h + 1)]
    yield "join", prep
    # A negative test on the smallest term of the second list gives
    # |a| < f*p/s. Keep this same bound in all subsequent comparisons.
    a_num, a_den = f * p, s
    old = p
    p = prep[-1]
    for i in range(j + 1):
        d = b * 2 ** i
        assert a_num * s ** d <= p * a_den
        p *= ratio(s, d)
        main = [p // s ** l for l in range(d - 1, -1, -1)]
        assert main[0] * s ** (d - 1) == p
        yield "supply", main

    forms, w = tree(s, b, j)
    assert p == 8 * b * s * j * old * w
    d = 2 * v + 1
    r = ratio(s, d)
    assert w < n * r
    for turn in range(6):
        assert a_num * s ** d <= p * a_den
        start = p
        p *= n * r
        main = [p // s ** l for l in range(3 * v, -1, -1)]
        extra = [p // u for u in forms]
        assert all(q * u == p and q > start for q, u in zip(extra, forms))
        assert main[0] * s ** (3 * v) == p
        if audit and n <= 7000:
            # At D the earlier block has already propagated the integer.
            middle = p // n
            assert middle == start * r
            if turn == 0:
                for a in (0, 1, -1, start // n - 1, 1 - start // n):
                    for k in range(n):
                        y = a + k * middle
                        accepted = all(s * min(y % q, (-y) % q) < q
                                       for q in extra + main[-v:])
                        assert accepted == (k == 0)
        yield "extend", sorted(set(main + extra))

    for _ in range(b):
        assert a_num * s ** d <= p * a_den
        p *= r
        main = [p // s ** l for l in range(d - 1, -1, -1)]
        assert main[0] * s ** (d - 1) == p
        yield "main", main
    assert p % (n ** 8) == 0


def schedule_checks():
    n_groups = n_tests = n_stages = 0
    for s in (3, 4, 5, 6, 8, 10, 17):
        p, factorial, n_tests_here = s ** 8, 1, 1
        for j in range(1, 5):
            b = 2 ** j
            n = s ** (b * b)
            initial = p
            assert p % (factorial * n ** 2) == 0
            first = True
            for kind, group in stage(s, j, p):
                start, end = p, group[-1]
                assert start < group[0] and sorted(set(group)) == group
                assert end % start == 0
                assert all(end % q == 0 and q % factorial == 0 for q in group)
                if kind != "join":
                    assert group[0] <= s * start
                    assert all(y <= s * x for x, y in zip(group, group[1:]))
                elif first:
                    assert j * factorial * n * n <= end
                p = end
                n_groups += 1
                n_tests += len(group)
                n_tests_here += len(group)
                first = False
            factorial *= j
            assert p % (n ** 8 * factorial) == 0
            assert p > initial * s ** (2 * b ** 3)
            assert p < s ** n_tests_here
            assert s ** n_tests_here <= p * s ** (b * 80 * s.bit_length())
            n_stages += 1
    return n_stages, n_groups, n_tests


def main():
    if not __debug__:
        raise RuntimeError("run without -O to enable the exact assertions")
    print("detector cases, extreme words and full-grid inputs:", *detector_checks())
    print("ordinary lifts, including the zero index:", lift_checks())
    print("stages, groups, new moduli:", *schedule_checks())
    for s in (3, 4, 5, 6, 10):
        j = 6
        forms, _ = tree(s, 2 ** j, j)
        print("base", s, "length", 4 ** j, "tree list length", len(forms))


if __name__ == "__main__":
    main()
