#!/usr/bin/env python3
"""Shift invariance of periodic blocks and construction from prescribed widths."""
from argparse import ArgumentParser
from collections import deque
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm, prod


def graph(windows):
    """Outgoing neighbors of each (period, length), including repeated inputs."""
    if any(not 0 < d < q for q, d in windows):
        raise ValueError("windows must satisfy 0 < length < period")
    return tuple(tuple(j for j, (r, _) in enumerate(windows)
                       if i != j and d % gcd(q, r))
                 for i, (q, d) in enumerate(windows))


def shortest(edges):
    """A shortest directed cycle, or () when there is no cycle."""
    best = ()
    for i in range(len(edges)):
        queue, parent = deque([i]), {i: None}
        while queue:
            j = queue.popleft()
            if i in edges[j]:
                path = []
                while j is not None:
                    path.append(j)
                    j = parent[j]
                if not best or len(path) < len(best):
                    best = tuple(reversed(path))
                if len(best) == 2:
                    return best
                break
            for u in edges[j]:
                if u not in parent:
                    parent[u] = j
                    queue.append(u)
    return best


def part(n, prev):
    """Largest divisor of n coprime to prev. No factorization is needed."""
    if n < 1 or prev < 1:
        raise ValueError("denominators must be positive")
    while True:
        g = gcd(n, prev)
        if g == 1:
            return n
        n //= g


def order(den):
    """Find a cyclic order realizing a first failure on the whole list.

    The two-index case can always be realized by using equal periods.
    For three or more indices, each shared prime forces adjacency. A path
    must end at a vertex having at least one private prime.
    """
    if any(n < 2 for n in den):
        raise ValueError("each denominator must be at least two")
    k = len(den)
    if k < 2:
        return ()
    if k == 2:
        return (0, 1)

    adj = [[] for _ in den]
    for i, j in combinations(range(k), 2):
        if gcd(den[i], den[j]) != 1:
            adj[i].append(j)
            adj[j].append(i)
    for i, near in enumerate(adj):
        if len(near) > 2:
            return ()
        if len(near) == 2 and gcd(den[i], den[near[0]], den[near[1]]) != 1:
            return ()

    # Start paths at their ends. A component left over is a cycle.
    taken, result = set(), []
    starts = [i for i in range(k) if len(adj[i]) < 2]
    for i in starts + list(range(k)):
        if i in taken:
            continue
        path = [i]
        taken.add(i)
        while True:
            nxt = next((j for j in adj[path[-1]] if j not in taken), None)
            if nxt is None:
                break
            taken.add(nxt)
            path.append(nxt)
        if len(adj[i]) == 2:
            return tuple(path) if len(path) == k else ()
        if len(path) > 1 and part(den[path[-1]], den[path[-2]]) == 1:
            path.reverse()
            if part(den[path[-1]], den[path[-2]]) == 1:
                return ()
        result.extend(path)
    return tuple(result)


def cycle_parts(den):
    return tuple(part(n, den[i-1]) for i, n in enumerate(den))


def realize(widths, indices):
    """Realize a chosen cycle. Add other inputs as sinks in input order."""
    if any(not 0 < w < 1 for w in widths):
        raise ValueError("widths must be strictly between zero and one")
    selected = set(indices)
    if len(indices) != len(selected) or not selected <= set(range(len(widths))):
        raise ValueError("cycle indices must be distinct and in range")
    w = [widths[i] for i in indices]
    den = [v.denominator for v in w]
    win = [None]*len(widths)
    if len(w) == 2:
        period = lcm(*den)
        for i, v in zip(indices, w):
            win[i] = (period, v.numerator*(period // v.denominator))
    elif len(w) >= 3:
        parts = cycle_parts(den)
        for j, (i, v) in enumerate(zip(indices, w)):
            win[i] = (v.denominator * parts[j-1], v.numerator * parts[j-1])
        edges = graph([win[i] for i in indices])
        if any(row != ((j+1) % len(w),) for j, row in enumerate(edges)):
            raise ValueError("the given order does not realize a single cycle")
        period = prod(den)
    else:
        raise ValueError("a first failure needs two or more windows")
    for i, v in enumerate(widths):
        if i not in selected:
            win[i] = (v.denominator * period, v.numerator * period)
            period *= v.denominator
    return tuple(win)


def largest(den):
    """Find the largest feasible first failure. Exponential in len(den)."""
    for n in range(len(den), 1, -1):
        for ind in combinations(range(len(den)), n):
            path = order([den[i] for i in ind])
            if path:
                return tuple(ind[i] for i in path)
    return ()


def cycle_count(widths, starts):
    """Exact count for a canonical cycle, in its least common period.

    An input residue modulo the previous assigned part has exactly
    numerator-many lifts in this window. Pass each lift to the next
    residue. Sum the weights of paths returning to their initial state.
    """
    if len(widths) != len(starts) or len(widths) < 3:
        raise ValueError("give one start per width and at least three widths")
    realize(widths, tuple(range(len(widths))))
    b = cycle_parts([w.denominator for w in widths])
    i = min(range(len(b)), key=b.__getitem__)
    total = 0
    for initial in range(b[i]):
        current = {initial: 1}
        for offset in range(1, len(widths)+1):
            j = (i+offset) % len(b)
            lo = starts[j]
            nxt = {}
            for x, weight in current.items():
                first = lo + (x-lo) % b[j-1]
                for k in range(widths[j].numerator):
                    y = (first+k*b[j-1]) % b[j]
                    nxt[y] = nxt.get(y, 0) + weight
            current = nxt
        total += current.get(initial, 0)
    return total


def describe(windows):
    edges = graph(windows)
    period = lcm(*(q for q, _ in windows))
    mean = period * prod(Fraction(d, q) for q, d in windows)
    print("period", period, "mean", mean)
    for i, ((q, d), row) in enumerate(zip(windows, edges)):
        print(i, "period", q, "length", d, "edges", *row)
    witness = shortest(edges)
    if witness:
        print("smallest failure", *witness)
    else:
        print("invariant for all shifts")


def fraction(arg):
    try:
        return Fraction(arg)
    except ZeroDivisionError as exc:
        raise ValueError("denominator must be nonzero") from exc


def main():
    parser = ArgumentParser(description=__doc__)
    groups = parser.add_subparsers(dest="which", required=True)
    inspect = groups.add_parser("graph", help="test fixed periods and lengths")
    inspect.add_argument("blocks", nargs="+", metavar="period:length")
    for name, msg in (("widths", "first failure using all the fractions"),
                      ("largest", "largest possible first failure (exponential)"),
                      ("count", "count for a cycle already in cyclic order")):
        command = groups.add_parser(name, help=msg)
        command.add_argument("widths", nargs="+", type=fraction, metavar="fraction")
        if name == "count":
            command.add_argument("--starts", type=int, nargs="+", required=True,
                                 help="first included residues in cyclic order")
    args = parser.parse_args()
    try:
        if args.which == "graph":
            describe([tuple(map(int, arg.split(":"))) for arg in args.blocks])
            return
        if any(not 0 < w < 1 for w in args.widths):
            raise ValueError("use proper positive fractions")
        if args.which == "count":
            print("hits", cycle_count(args.widths, args.starts))
            return
        den = [w.denominator for w in args.widths]
        ind = (largest if args.which == "largest" else order)(den)
        if not ind:
            print("no such first failure")
            return
        print("cycle indices", *ind)
        win = realize(args.widths, ind)
        describe(win)
        if len(ind) >= 3 and all(args.widths[i].numerator == 1 for i in ind):
            b = cycle_parts([den[i] for i in ind])
            print("on this cycle, sliding window", ind[b.index(min(b))],
                  "attains all counts from 0 to", min(b))
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
