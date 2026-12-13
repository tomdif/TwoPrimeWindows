#!/usr/bin/env python3
"""Exact cyclic calculations for correction positions in one dimension."""
from itertools import combinations, product


def subsets(word):
    mask = word
    while True:
        yield mask
        if mask == 0:
            return
        mask = (mask - 1) & word


def words(n, k):
    for indices in combinations(range(n), k):
        yield sum(1 << j for j in indices)


def phases(modulus, initial, multipliers):
    points = [initial % modulus]
    for a in multipliers:
        points.append(a * points[-1] % modulus)
    return points


def sums(modulus, points):
    values = [0]
    for x in points:
        values += [(s + x) % modulus for s in values]
    return values


def tests(n, residues, mask):
    """Test approximation, projection at zero, and completion for all targets."""
    exterior = (len(residues) - 1) ^ mask
    good = {z for z in range(n) if 3 * min(z, n - z) < n}
    reachable = {(residues[u] + z) % n for u in subsets(mask) for z in good}
    initial = set(residues)
    outside = {residues[a] for a in subsets(exterior)}
    approx = initial <= reachable
    projection = all((-a) % n in reachable for a in outside)
    complete = approx and projection and all((c - a) % n in reachable
                                              for a in outside for c in initial)
    return approx, projection, complete


def literal(n, residues, mask):
    """Check the three quantifier orders directly using all the labeled words."""
    exterior = (len(residues) - 1) ^ mask

    def hits(a, c):
        for w in subsets(mask):
            error = (residues[a | w] - residues[c]) % n
            if 3 * min(error, n - error) < n:
                return True
        return False

    return (all(hits(0, c) for c in range(len(residues))),
            all(hits(a, 0) for a in subsets(exterior)),
            all(hits(a, c) for a in subsets(exterior) for c in range(len(residues))))


def first(n, points, verify=False):
    residues = sums(n, points)
    result = [None, None, None]
    for k in range(len(points) + 1):
        for mask in words(len(points), k):
            values = tests(n, residues, mask)
            if verify:
                assert values == literal(n, residues, mask)
            for j, success in enumerate(values):
                if success and result[j] is None:
                    result[j] = k
        if not verify and result[-1] is not None:
            break
    assert None not in result
    return tuple(result)


def bound(b, v):
    return 1 + min(v // 2, (b + 1) // 3) if v else 0


def witness(b, v):
    k = bound(b, v) - 1
    q = 3 * max(1, k)
    assert 2 <= q - 1 <= b
    return q, phases(q, 1, [q - 1] * (v - 1))


def prefix_minima(n, points):
    """Optimize separately and jointly, retaining every working mask at each stage."""
    table = sums(n, points)
    valid = [0]
    indiv = []
    common = []
    for j in range(len(points)):
        end = 1 << (j + 1)
        sums_prefix = table[:end]
        ok = [w for w in range(end) if tests(n, sums_prefix, w)[2]]
        good = set(ok)
        valid = [v + t for v in valid for t in (0, end // 2) if v + t in good]
        indiv.append(min(bin(w).count("1") for w in ok))
        common.append(min(bin(w).count("1") for w in valid))
    return indiv, common


def main():
    points = phases(29, 1, (3,) * 4)
    residues = sums(29, points)
    assert first(29, points, True) == (1, 1, 2)
    assert tests(29, residues, 4) == (True, True, False)
    assert tests(29, residues, 5) == (True, True, True)
    assert first(29, phases(29, 1, (3,) * 7)) == (1, 1, 1)
    print("Open radius 1/3, positions numbered from 0.")
    print("Modulus 29, points", points)
    print("Minimum sizes (sublist, projection, completion) =", first(29, points))
    print("Single-position failures for universal completion")
    for j in range(5):
        mask = 1 << j
        a, c = min((a, c) for a in subsets(31 ^ mask) for c in range(32)
                   if all(10 <= (residues[a | w] - residues[c]) % 29 <= 19
                          for w in (0, mask)))
        print(f"  P={{{j}}}  outside={residues[a]}  target={residues[c]}")
    best = [(i, j) for i, j in combinations(range(5), 2)
            if tests(29, residues, (1 << i) + (1 << j))[-1]]
    print("Every optimal pair =", best)
    print("At length 8 the same initial point needs only one position.")

    separate, joint = prefix_minima(8, [1, 2, 4])
    assert separate == [0, 1, 1] and joint == [0, 1, 2]
    print("Doubling 1/8 at lengths 1 to 3")
    print("  new positions each length", separate)
    print("  shared positions", joint)
    for k in range(2, 10):
        q = 3 * k
        b = q - 1
        values = phases(q, 1, [b] * (2 * k - 1) + [q // 2])
        assert 3 * min(values[-1], q - values[-1]) > q
        assert values[:-1] == [1, b] * k
    print("Alternating witness then one large step, k=2,...,9.")
    print("  final prefix alone needs 1, the preceding prefix needs k+1.")

    count = 0
    gaps = 0
    for v in range(1, 6):
        for multipliers in product(range(2, 5), repeat=v - 1):
            b = max(multipliers, default=2)
            for q in range(1, 13):
                for initial in range(q):
                    values = phases(q, initial, multipliers)
                    separate, joint = prefix_minima(q, values)
                    assert first(q, values, v <= 3)[-1] == separate[-1]
                    assert max(separate) <= joint[-1] <= bound(b, v)
                    gaps += max(separate) < joint[-1]
                    count += 1
    print(f"Upper bound checked on {count} labeled mixed orbits, lengths 1 to 5.")
    print(f"Strict joint cost increase over the largest individual minimum on {gaps} orbits.")
    print("Direct comparison of both algorithms for every mask through length 3.")

    print("Sharp witness sizes, columns v=1,...,10")
    for b in (2, 3, 4, 5, 8, 11, 14, 17):
        row = [first(*witness(b, v))[-1] for v in range(1, 11)]
        assert row == [bound(b, v) for v in range(1, 11)]
        assert all(prefix_minima(*witness(b, v))[1][-1] == row[v - 1]
                   for v in range(1, 8))
        print(f"  b={b:2d}", *row)
    print("All checks passed.")


if __name__ == "__main__":
    main()
