#!/usr/bin/env python3
"""Independent direct checks for the finite-register theorem and overlap law."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod

from registers import example, law, sharp_law, shortest, supports, threshold, witness


def moves(dims):
    """Shift the original clocks, without any digit or Fourier formulas."""
    times = list(product(*(range(d) for d in dims)))
    keys = {x: i for i, x in enumerate(times)}
    return [[keys[tuple((u+v) % m for u, v, m in zip(x, b, dims))]
             for x in times] for b in times]


def shifted(rows, perms):
    return [[sum(row[j] << i for i, j in enumerate(perm)) for perm in perms]
            for row in rows]


def pop(x):
    return x.bit_count() if hasattr(int, "bit_count") else bin(x).count("1")


def histogram(parts):
    """Fix the first shift at zero using simultaneous translation."""
    result = Counter()
    for masks in product(*parts[1:]):
        joint = parts[0][0]
        for mask in masks:
            joint &= mask
        result[pop(joint)] += 1
    return result


def all_shifts(p, es, sizes=None):
    rows = example(p, es, sizes)
    n = len(rows)
    assert n == threshold(p, es)
    dims = [p**e for e in es]
    size = prod(dims)
    path = witness(p, es, rows)
    assert [i for i, _ in path] == list(range(n))
    assert all(sum(k) % d == 0 for k, d in zip(zip(*(k for _, k in path)), dims))
    weights = [sum(r) for r in rows]
    assert weights == [k*(size//p) for k in (sizes or [1]*n)]
    parts = shifted(rows, moves(dims))
    cases = 0
    for k in range(1, n+1):
        for indices in combinations(range(n), k):
            counts = histogram([parts[i] for i in indices])
            assert sum(counts.values()) == size**(k-1)
            cases += size**(k-1)
            if k < n:
                assert set(counts) == {Fraction(prod(weights[i] for i in indices), size**(k-1))}
            else:
                assert len(counts) > 1
                if sizes is None:
                    actual = {i: Fraction(v, size**(n-1)) for i, v in counts.items()}
                    assert actual == sharp_law(p, es), (p, es, actual)
    return cases


def direct_signed():
    """Pairs and triples of distinct nonconstant binary rows on the two-bit square, then signed rows."""
    dims = (2, 2)
    perms = moves(dims)
    total = 0
    for alphabet in ((0, 1), (-1, 0, 1)):
        rows = [x for x in product(alphabet, repeat=4) if len(set(x)) > 1]
        active = supports(2, [1, 1], rows)
        patterns = [[tuple(row[x] for x in sigma) for sigma in perms] for row in rows]
        for length in (2, 3):
            for idx in combinations(range(len(rows)), length):
                varying = set()
                for k in range(2, length+1):
                    for inds in combinations(idx, k):
                        v = {sum(prod(column) for column in zip(patterns[inds[0]][0], *rest))
                             for rest in product(*(patterns[i] for i in inds[1:]))}
                        if len(v) > 1:
                            varying.add(k)
                    if varying:
                        break
                answer = shortest(dims, [active[i] for i in idx])
                assert min(varying, default=0) == len(answer or ())
                total += 1
    return total


def all_maps(m, tmax):
    """Compose every rotation and pair of cuts, aggregating identical maps."""
    base = range(m)
    # Endpoints 1,...,m encode the carry cut m - (low shift).
    maps = Counter(tuple((x+(x >= u)-(x >= v)+c) % m for x in base)
                   for u, v in product(range(1, m+1), repeat=2) for c in base)
    states = {tuple(base): 1}
    for t in range(1, tmax+1):
        nxt = Counter()
        for state, weight in states.items():
            for f, n in maps.items():
                nxt[tuple(f[i] for i in state)] += weight*n
        states = nxt
        dist = Counter()
        for s, n in states.items():
            dist[sum(i == x for i, x in enumerate(s))] += n
        assert sum(dist.values()) == m**(3*t)
        assert tuple(Fraction(dist[i], m**(3*t)) for i in range(m+1)) == law(m, t)
    return len(states)


def compositions(m, k):
    for cuts in combinations(range(1, m), k-1):
        yield tuple(y-x for x, y in zip((0, *cuts), (*cuts, m)))


def gap_trace(m, k, tmax):
    """Return-path counts on positive compositions. Discard hits on a face."""
    space = list(compositions(m, k))
    assert len(space) == comb(m-1, k-1)
    links = {}
    for gaps in space:
        edges = Counter()
        for i, j in product(range(k), repeat=2):
            target = list(gaps)
            target[i] += 1
            target[j] -= 1
            if min(target) > 0:
                edges[tuple(target)] += gaps[i]*gaps[j]
        links[gaps] = edges
    trace = [0]*(tmax+1)
    for start in space:
        current = {start: 1}
        for t in range(tmax+1):
            trace[t] += current.get(start, 0)
            if t == tmax:
                break
            nxt = Counter()
            for state, weight in current.items():
                for target, n in links[state].items():
                    nxt[target] += weight*n
            current = nxt
    for t, observed in enumerate(trace):
        spectral = sum(comb(j-2, k-2)*(m*m-j*(j-1))**t for j in range(k, m+1))
        assert observed == spectral
        mass = law(m, t)
        moment = sum(comb(j, k)*mass[j] for j in range(k, m+1))
        assert k*moment*m**(2*t) == observed
    return len(trace)

def binary_masks(es):
    """Every query either returns the independent count or tests one mask."""
    rows = example(2, es)
    dims = [2**e for e in es]
    factor = prod(dims)//(2**len(rows))
    perms = moves(dims)
    masks = shifted(rows, perms)
    times = list(product(*(range(d) for d in dims)))
    targets = Counter()
    for indices in product(range(len(times)), repeat=len(rows)-1):
        shifts = [times[j] for j in (0, *indices)]
        cursor, mask = 0, []
        for i, e in enumerate(es):
            if e >= 2:
                mask.append((shifts[cursor][i]-shifts[cursor+1][i]) % 2)
                cursor += 1
            cursor += 1
        x = masks[0][0]
        for r, u in enumerate(indices, 1):
            x &= masks[r][u]
        assert (pop(x) != factor) == (not any(mask))
        targets[tuple(mask)] += 1
    assert len(targets) == 2**sum(e >= 2 for e in es)
    assert len(set(targets.values())) == 1
    return sum(targets.values())


def main():
    cases = 0
    for p, es in [(2, [1]), (2, [1, 1]), (3, [1, 1]), (2, [1, 1, 1, 1]),
                  (2, [2, 1]), (3, [2, 1]), (2, [2, 2]), (2, [3, 1]), (3, [2, 2])]:
        cases += all_shifts(p, es)
        print("p", p, "exponents", es, "size", threshold(p, es),
              "law", *(f"{k}={v}" for k, v in sharp_law(p, es).items()))
    print("all singleton examples, reduced phase vectors", cases)
    varied = 0
    for p, es in [(3, [2, 1]), (3, [1, 1]), (5, [2]), (3, [2, 2])]:
        n = threshold(p, es)
        for sizes in product(range(1, p), repeat=n):
            varied += all_shifts(p, es, sizes)
    print("all prescribed sizes, reduced phase vectors", varied)
    print("integer families checked by direct summation", direct_signed())
    print("binary masks, reduced phase vectors",
          sum(binary_masks(es) for es in ([2], [2, 1], [2, 2], [3, 1])))
    for m in range(2, 8):
        t = {6: 5, 7: 3}.get(m, 8)
        print("alphabet", m, "splits 1 through", t, "final distinct maps", all_maps(m, t))
    print("gap chain traces and factorial moments",
          sum(gap_trace(m, k, 4) for m in range(2, 10) for k in range(2, m+1)))
    for m, t in [(2, 100), (3, 31), (7, 16), (10, 80), (101, 12)]:
        mass = law(m, t)
        assert all(x >= 0 for x in mass) and sum(mass) == 1
        assert sum(i*x for i, x in enumerate(mass)) == 1
        assert 1-mass[1] == Fraction(m*m-2, m*m)**t
        assert sum((i-1)**2*x for i, x in enumerate(mass)) == sum(
            Fraction(m*m-j*(j-1), m*m)**t for j in range(2, m+1))
    print("PASS")


if __name__ == "__main__":
    main()
