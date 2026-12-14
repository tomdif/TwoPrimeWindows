#!/usr/bin/env python3
"""Independent enumeration and variance checks for periodic words."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import gcd, lcm, prod

from words import (active, add_orders, counts, digit_cycle, digit_phases,
                   distribution, energies, exceptional, five_shifts, shortest)


def check_transitions():
    for d in range(1, 49):
        for e in range(1, 49):
            sums = {(Fraction(a, d)+Fraction(b, e)).denominator
                    for a in range(d) if gcd(a, d) == 1
                    for b in range(e) if gcd(b, e) == 1}
            assert set(add_orders(d, e)) == sums
    print("exact order transitions", 48**2)


def rotations(word):
    return [word[i:] + word[:i] for i in range(len(word))]


@lru_cache(None)
def direct_varies(rows):
    # Remove the common translation, then enumerate every remaining choice.
    first, *tail = rows
    reference = sum(prod(v) for v in zip(*rows))
    for rest in product(*(rotations(row) for row in tail)):
        if sum(prod(v) for v in zip(first, *rest)) != reference:
            return True
    return False


@lru_cache(None)
def support(row):
    e = energies(row)
    assert e[1] == sum(row)**2
    assert sum(e.values()) == len(row)*sum(a*a for a in row)
    assert min(e.values()) >= 0
    return active(row)


def direct_minimum(rows):
    for k in range(2, len(rows)+1):
        for sub in combinations(rows, k):
            if direct_varies(sub):
                return k
    return 0


def check_direct():
    total = 0
    for n in range(2, 9):
        binary = [row for row in product((0, 1), repeat=n)
                  if row == min(rotations(row))]
        for rows in combinations_with_replacement(binary, 3):
            path = shortest(tuple(map(support, rows)))
            assert len(path) == direct_minimum(rows)
            if path:
                assert direct_varies(tuple(rows[i] for i, _, _ in path))
            total += 1
    print("binary triples up to cyclic rotation", total)

    signed = 0
    for n in range(2, 6):
        ternary = [row for row in product((-1, 0, 1), repeat=n)
                   if row == min(rotations(row))]
        for rows in combinations_with_replacement(ternary, 3):
            path = shortest(tuple(map(support, rows)))
            assert len(path) == direct_minimum(rows)
            if path:
                assert direct_varies(tuple(rows[i] for i, _, _ in path))
            signed += 1
    print("signed triples up to cyclic rotation", signed)

    # Every binary word has positive mean except the all-zero row.
    # At period six, also check all quadruples of rotation representatives.
    count = 0
    binary = [row for row in product((0, 1), repeat=6) if row == min(rotations(row))]
    for rows in combinations_with_replacement(binary, 4):
        path = shortest(tuple(map(support, rows)))
        assert len(path) == direct_minimum(rows)
        count += 1
    print("binary quadruples at period six", count)


def autocorrelation(row):
    """Cyclic autocorrelation by one integer product with no carries."""
    n = len(row)
    width = (n.bit_length()+7)//8
    def pack(seq):
        return int.from_bytes(b"".join(x.to_bytes(width, "little") for x in seq),
                              "little")
    raw = (pack(row) * pack(reversed(row))).to_bytes(2*n*width, "little")
    c = [int.from_bytes(raw[j:j+width], "little")
         for j in range(0, len(raw), width)]
    return [c[n-1+j]+c[j-1] for j in range(n)]


def spread(data, period):
    """Variance times period**(2*m-2) for m rows."""
    acc = [1]*period
    total = 1
    for ac in data:
        n = len(ac)
        scale = period // n
        assert scale*n == period
        total *= ac[0]*scale
        for i in range(period):
            acc[i] *= ac[i % n]*scale
    return period**(len(data)-1)*sum(acc) - total*total


def check_correlation():
    count = 0
    for n in range(1, 10):
        for row in product((0, 1), repeat=n):
            a = autocorrelation(row)
            d = [sum(x*y for x, y in zip(row, v)) for v in rotations(row)]
            assert a == d
            count += 1
    print("packed vs direct autocorrelations", count)


def check_cycles():
    cases = values = 0
    for primes in [(2, 3), (3, 5), (2, 3, 5), (3, 5, 7), (2, 3, 5, 7)]:
        for bits in product((0, 1), repeat=len(primes)):
            split = [p for p, b in zip(primes, bits) if b]
            rows = digit_cycle(primes, split)
            assert len(rows) == len(primes)+sum(bits)
            period = prod(primes)*prod(split)
            assert period == lcm(*map(len, rows))
            assert len(shortest(tuple(map(active, rows)))) == len(rows)
            ac = [autocorrelation(w) for w in rows]
            # With positive means, invariance passes to subfamilies by averaging.
            for j in range(len(rows)):
                assert spread(ac[:j]+ac[j+1:], period) == 0
            for h in range(min(primes)+1):
                shifts = digit_phases(primes, split, h)
                assert counts(rows, shifts) == h
                values += 1
            cases += 1
    print("digit cycles", cases, "attained counts", values)


def reduced_law(q, p):
    """Count every residual phase independently after summing the top three digits."""
    from collections import Counter

    def h(x):
        return (x == 0) - (x == 1)

    ys = range(p)
    digits = [(h(y), h((y+i) % p), h((y+j) % p))
              for i in ys for j in ys for y in ys]
    tallies = Counter()
    for i, j in product(ys, repeat=2):
        start = (p*i+j)*p
        triples = digits[start:start+p]
        for e, f, g in product((-1, 1), repeat=3):
            # Integrate each high digit in its own row. The lower two digits
            # and the parity are fixed, and the p coordinate runs freely.
            mass = {}
            for u, v, x in product((-1, 0, 1), (-1, 0, 1), (0, 1)):
                s = 1-2*x
                mass[u, v, x] = sum((1+e*s*a)*(1+f*s*b*u)*(1+g*s*c*v)
                                     for a, b, c in triples)
            for a, b in product(range(q), range(q*q)):
                prefix = [0]
                base = 0
                for w in range(q*q):
                    u = h((w+a) % q)
                    v = h((w+b)//q % q)
                    base += mass[u, v, 1]
                    prefix.append(prefix[-1]+mass[u, v, 0]-mass[u, v, 1])
                # The first row fixes digit three. As the second row moves,
                # its zero digit selects a prefix, a suffix, or the empty set.
                for diff in prefix[1:]:
                    tallies[base+diff] += 1
                    tallies[base+prefix[-1]-diff] += 1
                tallies[base] += (q-2)*q*q
    total = 8*p*p*q**6
    assert sum(tallies.values()) == total
    return {k: Fraction(v, total) for k, v in tallies.items()}


def check_extra(q, p):
    rows = exceptional(q, p)
    n = 2*p*q**6
    assert lcm(*map(len, rows)) == n
    assert len(shortest(tuple(map(active, rows)))) == len(rows)
    data = [autocorrelation(row) for row in rows]
    checked = 0
    for k in range(1, 5):
        for sub in combinations(data, k):
            assert spread(sub, n) == 0
            checked += 1
    v = Fraction(spread(data, n), n**8)
    assert v == Fraction(384*(q-1), p*p*q**4)
    law = distribution(q, p)
    assert law == reduced_law(q, p)
    assert v == sum((k-p*q*q)**2*a for k, a in law.items())
    for k in law:
        assert counts(rows, five_shifts(q, p, k-p*q*q)) == k
    print("period", n, "invariant proper subfamilies", checked,
          "fivefold counts", *law, "variance", v)
    print("reduced phase choices", 8*p*p*q**6, "probabilities", *law.values())


if __name__ == "__main__":
    check_transitions()
    check_direct()
    check_correlation()
    check_cycles()
    check_extra(3, 5)
    check_extra(5, 3)
