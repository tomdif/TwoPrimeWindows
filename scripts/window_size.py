#!/usr/bin/env python3
"""Compute the sharp recurrent side W(p,r) with exact integer intervals.

Run with two positional arguments, for example
    python3 scripts/window_size.py 5 5
A positive --limit gives a resource guard on expansion of the pruned graph.
With --limit 0 (default) there is no cutoff. Complexity can grow rapidly.
"""
import argparse
from itertools import count
from math import lcm
from check_middle_sampling import refine, union
from check_recurrent_windows import classify


def meet(a, b):
    """Intersect lists of half-open ranges of integer indices."""
    i = j = 0
    parts = []
    while i < len(a) and j < len(b):
        x, y = a[i]
        z, w = b[j]
        if max(x, z) < min(y, w):
            parts.append((max(x, z), min(y, w)))
        if y <= w:
            i += 1
        if w <= y:
            j += 1
    return parts


def weight(rows):
    return sum(b-a for a,b in rows)


def image(row, S, B):
    parts = []
    for a, b in row:
        if (b-a)*B >= S:
            return [(0, S)]
        start = a*B % S
        stop = start + (b-a)*B
        parts.append((start, min(S,stop)))
        if stop > S:
            parts.append((0, stop-S))
    return union(sorted(parts))


def preimage(row, S, B):
    """Indices with at least one outgoing neighbor in row."""
    assert S % B == 0
    step = S // B
    base = union((x//B, (y+B-1)//B) for x,y in row)
    return union((x+k*step, y+k*step) for k in range(B) for x,y in base)


def core(row, S, B):
    counts = [weight(row)]
    while row:
        both = meet(meet(row, image(row,S,B)), preimage(row,S,B))
        if both == row:
            break
        assert weight(both) < counts[-1]
        counts.append(weight(both))
        row = both
    return row, counts


def contains(row, x):
    from bisect import bisect_right
    j = bisect_right(row, (x+1,)) - 1
    return j >= 0 and x < row[j][1]


def short_loop(row, S, B, w, p):
    """Fast lower certificate by two distinct return paths at zero."""
    if not contains(row, 0):
        return
    for k in sorted({z**h for z in (2,p) for h in range(w+1)}):
        n = k
        i = 0
        path = [0]
        while True:
            n, t = divmod(n, B)
            i = (i + S*t) // B
            if not contains(row, i):
                break
            path.append(i)
            if not n and not i:
                if any(path):
                    return k, path
                break


def survey(p, r, limit=0):
    if p < 3 or not p%2 or r < 2:
        raise ValueError("p must be odd and >= 3, r >= 2")
    B = 2*p
    den = r
    cells = [[(0,i),(i+1,r)] for i in range(r)]
    for w in count(0):
        if w:
            cells, den = refine(cells, den, 2)
            cells, den = refine(cells, den, p)
        factor = lcm(B,den)//den
        S = den * factor
        row = union(sorted((a*factor,b*factor) for xs in cells for a,b in xs if a<b))
        result = {"side":w+1, "S":S, "bad":weight(row)}
        witness = short_loop(row,S,B,w,p)
        if witness:
            k, path = witness
            result.update(branch=True, jump=k, inverse_loop=path)
        else:
            row, counts = core(row,S,B)
            if limit and counts[-1] > limit:
                raise RuntimeError(f"pruned core has {counts[-1]} cells at side {w+1}")
            _, adj, records, branching, _ = classify(row,S,B)
            result.update(branch=branching, pruning=counts,
                          cycles=sorted((v,e) for v,e,_,_ in records))
            if branching:
                for v,e,words,paths in records:
                    if e>v:
                        a,b = paths
                        assert a[0] == b[0]
                        assert a+b != b+a
                        result["two_loops"] = [a + [a[0]], b + [b[0]]]
                        break
            else:
                assert all(v==e for v,e,_,_ in records)
        yield result
        if not result["branch"]:
            return


def window_size(p,r,limit=0):
    for record in survey(p,r,limit):
        if not record["branch"]:
            return record["side"]
    raise AssertionError("generator stopped without certificate")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("p", type=int)
    parser.add_argument("r", type=int)
    parser.add_argument("--limit", type=int, default=0)
    args = parser.parse_args()
    for record in survey(args.p,args.r,args.limit):
        print(record, flush=True)
    print("sharp recurrent side", record["side"])
