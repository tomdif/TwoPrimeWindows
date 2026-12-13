#!/usr/bin/env python3
"""Count cycles that one failure run can traverse, and certify their periods."""
from collections import Counter, deque
from fractions import Fraction as F
from math import gcd, lcm
from check_middle_sampling import stages
from check_recurrent_windows import classify


def chains(A, cycles):
    """Contract each cycle and find the heaviest path in the resulting DAG."""
    group = {v: v for v in A}
    weight = set()
    for nv, ne, words, paths in cycles:
        assert nv == ne == len(paths[0]) and len(paths) == 1
        root = min(paths[0])
        weight.add(root)
        for v in paths[0]:
            group[v] = root
    # Parallel edges are allowed and contribute separately to indegree.
    G = {key: [] for key in group.values()}
    indeg = dict.fromkeys(G, 0)
    for i, out in A.items():
        for j in out:
            x, y = group[i], group[j]
            if x != y:
                G[x].append(y)
                indeg[y] += 1
            else:
                assert x in weight
    Q = deque(v for v in G if indeg[v] == 0)
    count = 0
    dist = {v: int(v in weight) for v in G}
    while Q:
        x = Q.popleft()
        count += 1
        for y in G[x]:
            dist[y] = max(dist[y], dist[x] + int(y in weight))
            indeg[y] -= 1
            if indeg[y] == 0:
                Q.append(y)
    assert count == len(G)
    return max(dist.values(), default=0)


def at_width(p, r, w):
    z, S, row = next(t for t in stages(p,r,w) if t[0] == w)
    B = 2*p
    S, A, records, branching, _ = classify(row, S, B)
    assert not branching and 0 < len(A) < S
    periods = Counter()
    denominators = Counter()
    for nv, ne, words, paths in records:
        # Read the vertices in the graph's orientation (later to earlier).
        digits, = words
        periods[len(digits)] += 1
        f = sum(d*B**(nv-1-i) for i,d in enumerate(digits))
        point = F(f, B**nv-1)
        for idx in paths[0]:
            assert idx <= S*point <= idx+1
            point = point*B - (idx*B//S)
        assert point == F(f, B**nv-1)
        denominators[point.denominator] += 1
    k = chains(A, records)
    M = lcm(*denominators)
    assert gcd(M,B) == 1
    # The two infinitesimal sides can lie in the same cell.
    # At 0 the left side wraps into the last cell.
    good = [(a, side) for a in range(M) for side in [-1, 1]
            if ((S*a - int(side<0))//M)%S not in A]
    for a in range(M):
        for side in (-1, 1):
            i = ((S*a - int(side<0))//M)%S
            j = ((S*(B*a%M) - int(side<0))//M)%S
            assert (j - i*B)%S < B
            if i in A and j in A:
                assert j in A[i]
    return k, M, sorted(periods.items()), sorted(denominators.items()), good[:1]


def main():
    table = {3:[2,3,5,9,9,11,11], 5:[3,6,6,6], 7:[3,8,8],
             11:[3,5,5], 13:[3,12]}
    linked = {(3,5): (2,115), (3,6): (2,115), (3,7): (3,805),
              (3,8): (3,805), (11,3): (2,21), (11,4): (3,21)}
    print("p r side k M all_bad good_example period_counts denominator_counts")
    for p, sides in table.items():
        for r, side in enumerate(sides, start=2):
            k, M, periods, denominators, witness = at_width(p, r, side-1)
            expected = linked.get((p,r))
            if expected is None:
                expected = (1, 1 if r==2 or p==3 else 17187 if p==13 else 3)
            assert (k,M) == expected
            assert bool(witness) == (M > 3)
            print(p, r, side, k, M, not witness, witness, periods, denominators)


if __name__ == "__main__":
    main()
