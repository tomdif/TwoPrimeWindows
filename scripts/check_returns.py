#!/usr/bin/env python3
"""Enumerate closed simultaneous approximation tests and oriented grid tests."""
from fractions import Fraction
from itertools import groupby


def subsums(s, v):
    out = [0]
    for i in range(v):
        out += [k + s ** i for k in out]
    return out[1:]


def real_masks(s, sums):
    # Each k rules out closed intervals [j/k+1/(s*k), (j+1)/k-1/(s*k)].
    # By reflection it is enough to sweep [0,1/2]. At a shared endpoint,
    # insert starts, record the pattern, then remove ends.
    events = []
    for i, k in enumerate(sums):
        for j in range((k + 1) // 2):
            events.append((Fraction(s * j + 1, s * k), 1 << i))
            events.append((Fraction(s * (j + 1) - 1, s * k), -(1 << i)))
    masks = {}
    active = 0
    for x, group in groupby(sorted(events), key=lambda t: t[0]):
        if 2*x > 1:
            break
        starts = ends = 0
        for _, code in group:
            if code > 0:
                starts |= code
            else:
                ends |= -code
        assert not active & starts and active & ends == ends
        active |= starts
        if starts:
            masks.setdefault(active, x)
        active ^= ends
    return masks


def grid_masks(s, v, sums, closed):
    n = s ** v
    masks = {}
    for u in range(1, n):
        mask = sum(1 << i for i, k in enumerate(sums)
                   if n <= s * (k * (s-1) * u % n) < (s-1) * n + closed)
        if mask:
            masks.setdefault(mask, u)
    return masks


def bits(z):
    while z:
        bit = z & -z
        yield bit.bit_length() - 1
        z ^= bit


def pop(z):
    return bin(z).count("1")


def solve(masks, n, limit):
    """Bitset of candidates per word. Branch at a least frequent word."""
    full = (1 << n) - 1
    choices = sorted(masks, key=pop, reverse=True)
    if full in masks:
        return [masks[full]]
    seen = [0] * n
    for j, mask in enumerate(choices):
        for i in bits(mask):
            seen[i] |= 1 << j
    order = sorted(range(n), key=lambda i: pop(seen[i]))
    rows = [(1 << i, seen[i]) for i in order]

    def search(open_mask, count, candidates):
        if not open_mask:
            return []
        if count == 1:
            for bit, hit in rows:
                if open_mask & bit:
                    candidates &= hit
                    if not candidates:
                        return None
            return [masks[choices[(candidates & -candidates).bit_length() - 1]]]
        pivot = next(hit for bit, hit in rows if open_mask & bit)
        for j in bits(pivot & candidates):
            mask = choices[j]
            candidates ^= 1 << j
            found = search(open_mask & ~mask, count - 1, candidates)
            if found is not None:
                return [masks[mask]] + found
        return None

    for count in range(2, limit + 1):
        ans = search(full, count, (1 << len(choices)) - 1)
        if ans is not None:
            return ans
    return None


def run(s, v, upper=5):
    sums = subsums(s, v)
    n = s ** v
    real = real_masks(s, sums)
    design = solve(real, len(sums), upper)
    if design:
        for k in sums:
            assert any(s * min(k*x % 1, -k*x % 1) >= 1 for x in design)
    grid = grid_masks(s, v, sums, False)
    gclosed = grid_masks(s, v, sums, True)
    symmetric = solve(gclosed, len(sums), upper)
    if symmetric:
        for k in sums:
            assert any(n <= s * ((s-1)*k*u % n) <= (s-1)*n for u in symmetric)
    restricted = solve(grid, len(sums), upper)
    if restricted:
        for k in sums:
            assert any(n <= s * ((s - 1) * k * u % n) < (s - 1) * n for u in restricted)
    assert design and symmetric and restricted
    assert len(design) <= len(symmetric) <= len(restricted) <= 2*len(symmetric)
    assert len(restricted) <= 2 * len(design) + (s == 3)
    assert (len(design) == 1) == (v <= s-2) == (len(restricted) == 1)
    return (f"s={s} v={v} patterns={len(real)},{len(gclosed)},{len(grid)} "
            f"D={len(design)} {','.join(map(str, design))} "
            f"G={len(symmetric)} {','.join(map(str, symmetric))} "
            f"E={len(restricted)} {','.join(map(str, restricted))}")


if __name__ == "__main__":
    print("Patterns and witnesses for real closed D, grid closed G, grid half-open E")
    print("D lists coordinates. G and E list multipliers u for x=(s-1)*u/s^v.")
    for s, high in [(3, 6), (4, 5), (5, 5), (6, 5), (7, 4), (8, 4)]:
        for v in range(1, high + 1):
            print(run(s, v), flush=True)
