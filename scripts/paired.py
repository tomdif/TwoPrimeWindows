#!/usr/bin/env python3
"""Exact counts and moduli for the two-chain recognition schedule.

The CLI uses s**exponent as the cutoff. The functions count(s, X) and
moduli(s, X) accept any integer cutoff. The default parameters agree
with the Lean construction. No floating point logarithms are used.
"""

import argparse
from dataclasses import dataclass
from heapq import merge
from itertools import count as integers


@dataclass(frozen=True)
class Band:
    """A geometric progression ending at end, with optional other tests.

    If cut is true, every previous test divides end. A false flag
    leaves open whether this happens to hold.
    """

    end: int
    base: int
    length: int
    extra: tuple = ()
    cut: bool = True

    def first(self):
        return self.end // self.base ** (self.length - 1)

    def through(self, x):
        """Increasing distinct moduli up to x, without storing the chain."""
        def chain():
            q = self.first()
            for _ in range(self.length):
                if q > x:
                    return
                yield q
                q *= self.base

        for q in merge(chain(), self.extra):
            if q > x:
                return
            yield q

    def size(self, x):
        """Number through x, using at most logarithmically many comparisons."""
        if x >= self.end:
            return self.length + len(self.extra)
        low, high = 0, self.length
        first = self.first()
        while low < high:
            mid = (low + high) // 2
            if first * self.base ** mid <= x:
                low = mid + 1
            else:
                high = mid
        return low + sum(q <= x for q in self.extra)


def offset(s):
    if not isinstance(s, int) or s < 3:
        raise ValueError("the base must be an integer at least three")
    return 2 + s * (2 * s - 6)


def depth(s):
    return (2 * offset(s) - 1).bit_length()


def parameters(s, d):
    """Return D, V, W, u of PAIRED.md."""
    m = offset(s)
    big = s ** d
    v = 1 + (big - 1) // (s - 1)
    w = big + m
    u = (w + 1) // (s - 1)
    return big, v, w, u


def main_band(s, d, end, v):
    # V is strictly between s**(d-1) and s**d here. Powers of two
    # can coincide with powers of s precisely for power-of-two bases.
    c = depth(s)
    stride = s.bit_length() - 1 if (s & (s - 1)) == 0 else c + 1
    extra = {end // v}
    extra.update(end >> j for j in range(1, c + 1) if j % stride)
    return Band(end, s, d + 1, tuple(sorted(extra)))


def bands(s):
    """Generate all bands, in order. Stop as soon as the cutoff is reached."""
    c = depth(s)
    p = s ** c
    yield Band(p, s, 1)
    for i in integers():
        f = 2 * (i + 1)
        t = (f - 1).bit_length() - 1
        h = (s - 1).bit_length() * c + i
        if t:
            yield Band(p << t, 2, t, cut=False)
        p = (p * f) << h
        yield Band(p, 2, h + 1)
        d = c
        for _ in range(1 << i):
            big, v, w, u = parameters(s, d)
            b = v * p
            yield Band(b, s, d)
            yield main_band(s, d, w * b, v)
            y = big * u * b
            yield Band(y, s, d, (y // 2,), cut=False)
            p = w * y
            yield main_band(s, d, p, v)
            d *= 2


def moduli(s, x):
    """Generate all tests up to x, ordered and without repetitions."""
    if x <= 0 or depth(s) >= x.bit_length():
        return
    for band in bands(s):
        yield from band.through(x)
        if band.end >= x:
            return


def count(s, x):
    """Compute N(x), skipping whole geometric progressions."""
    if x <= 0 or depth(s) >= x.bit_length():
        return 0
    total = 0
    for band in bands(s):
        total += band.size(x)
        if band.end >= x:
            return total


def main():
    parser = argparse.ArgumentParser(description="Count tests through base**exponent.")
    parser.add_argument("base", type=int)
    parser.add_argument("exponent", type=int)
    parser.add_argument("--list", action="store_true", help="show the actual test moduli")
    args = parser.parse_args()
    s, k = args.base, args.exponent
    if s < 3 or k < 0:
        parser.error("use an integer base >= 3 and a nonnegative exponent")
    if args.list and (s.bit_length() * k > 13000):
        parser.error("choose a smaller exponent to print moduli, or omit --list")
    x = s ** k
    n = count(s, x)
    print(f"base={s} exponent={k} tests={n} surplus={n-k}")
    if args.list:
        for q in moduli(s, x):
            print(q)


if __name__ == "__main__":
    main()
