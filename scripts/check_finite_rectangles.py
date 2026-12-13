#!/usr/bin/env python3
"""All missed thirds on finite two-prime rectangles.

Every survivor modulo the enlarged corner reduces to a survivor at the
preceding corner. Starting from 1, enumerate every lift and test by literal
remainders. No use of the 432 covering proof enters this recursion.
"""


def divisors(a, b):
    return [2**i * 3**j for i in range(a+1) for j in range(b+1)]


def hit_labels(x, moduli):
    labels = set()
    for m in moduli:
        j, rem = divmod(3 * (x % m), m)
        if rem:
            labels.add(j)
    return labels


def next_survivors(a, b, cache):
    q = 2**a * 3**b
    if (a, b) == (0, 0):
        return {0}
    if a and b:
        choices = [(2, cache[a-1, b]), (3, cache[a, b-1])]
        factor, prior = min(choices, key=lambda z: z[0] * len(z[1]))
    elif a:
        factor, prior = 2, cache[a-1, 0]
    else:
        factor, prior = 3, cache[0, b-1]
    m = q // factor
    tests = divisors(a, b)
    return {x + j*m for x in prior for j in range(factor)
            if len(hit_labels(x + j*m, tests)) < 3}


def predicted(a, b):
    q = 2**a * 3**b
    out = {k*q//6 for k in range(6)}
    for n in (1, 2, 4):
        for c in (0, q//2):
            if a == 4 and n == 4 and c:
                continue
            out.update(((c+n) % q, (c-n) % q))
    return out


def main():
    cache, comparisons = {}, 0
    for a in range(11):
        for b in range(9):
            residues = next_survivors(a, b, cache)
            cache[a,b] = residues
            if a >= 4 and b >= 3:
                assert residues == predicted(a,b)
                assert len(residues) == (16 if a == 4 else 18)
                comparisons += 1
            if (a,b) in ((4,3),(5,3),(5,5)):
                q = 2**a * 3**b
                tests = divisors(a,b)
                direct = {x for x in range(q) if len(hit_labels(x, tests)) < 3}
                assert residues == direct
                print("Q", q, "misses", sorted(direct))
    print("complete rectangle lists checked", comparisons)


if __name__ == "__main__":
    main()
