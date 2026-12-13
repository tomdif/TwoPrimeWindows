#!/usr/bin/env python3
"""Exact integer checks for the marked-digit theorems and phase compression."""
from itertools import product
from math import isqrt


def log2ceil(n):
    return (max(1, n) - 1).bit_length()


def cost(s, length):
    return length + log2ceil(length) + 2 * (log2ceil(s * s) + 1)


def slim(s, n, length):
    """Reduce modulo n only after choosing the multipliers."""
    def visit(w):
        if w <= 2:
            return {sign * 2**j for sign in (-1, 1)
                    for j in range(log2ceil(s * s) + 1)}
        m = 1 + (w - 1) // 2 + (w - 1) % 2
        d = w - m + 1
        assert 1 <= d <= m
        ratio = (s**d - 1) // (s - 1) + 1
        return {s**i for i in range(d)} | {ratio * z for z in visit(m)}

    out = {z % n for z in visit(length)} - {0}
    assert len(out) <= cost(s, length)
    return out


def caught(s, n, k, probes):
    return any(n <= s * (u*k % n) < (s - 1) * n for u in probes)


def layout(v, marks):
    stop = 1 + max(marks, default=-1)
    tail = v - stop
    marks = sorted(marks)
    inner = max((a - b - 1 for a, b in zip(marks, [-1] + marks)), default=0)
    return stop, inner, tail


def selected(marks, width):
    return sorted({p // width: p for p in sorted(marks)}.values())

def build(s, v, marks, width, extra_digit):
    stop, inner, upper = layout(v, marks)
    depth = v + int(extra_digit)
    n = s**depth
    if extra_digit:
        marks = marks | {v}
        stop, inner, upper = layout(depth, marks)
    chosen = selected(marks, width)
    root, tests = 0, set()
    for p in chosen:
        z = s**(depth-1-p)
        root += (s-2) * z
        tests.update([z, root])
    if chosen:
        tests.update(root*z for z in slim(s, n, inner+width))
    if upper:
        tests.update(slim(s, n, upper))
    tests = {z % n for z in tests} - {0}
    bound = 2*min(len(marks), (stop+width-1)//width)
    bound += cost(s, inner+width) + cost(s, upper)
    assert len(tests) <= bound
    return n, tests


def check(s, v):
    n = s**v
    digits = [tuple(reversed(w)) for w in product(range(s), repeat=v)]
    words = [sum((d == s-1) << i for i, d in enumerate(w)) for w in digits]
    cases = checked = 0
    for pattern in range(2**v):
        marks = {j for j in range(v) if (pattern >> j) & 1}
        stop, inner, top = layout(v, marks)
        assert stop + top == v
        gap = max(inner, top)
        assert gap == max((j-i for i in range(v+1) for j in range(i, v+1)
                           if not marks.intersection(range(i, j))))
        inputs = [k for k in range(1, n) if not pattern & words[k]]
        assert len(inputs) == (s-1)**len(marks) * s**(v-len(marks)) - 1
        for w in {1, isqrt(v)+1, v}:
            for lifted in (False, True):
                modulus, probes = build(s, v, marks, w, lifted)
                assert len(probes) >= (gap if lifted else inner+top+bool(marks))
                assert all(caught(s, modulus, k, probes) for k in inputs)
                checked += len(inputs)
        cases += 1
    return cases, checked


def check_seed(s, largest=300):
    cases = 0
    for n in range(1, largest+1):
        for length in range(0, 12):
            probes = slim(s, n, length)
            bound = s**length
            assert all(caught(s, n, k, probes) or bound * min(k, n-k) < n
                       for k in range(n))
            cases += n
    return cases


def main():
    print("Marked digits. All phases calculated as integer remainders.")
    print("The construction checks both periods and up to three block widths.")
    total = 0
    for s in range(3, 10):
        covered = check_seed(s)
        print(f"s={s} phase compression checks {covered}")
        total += covered
    print("Total compression checks", total)
    total_cases = total_inputs = 0
    for s, limit in ((3, 7), (4, 6), (5, 5), (6, 4), (7, 4), (8, 4)):
        cases = checked = 0
        for v in range(1, limit+1):
            count, runs = check(s, v)
            cases += count
            checked += runs
        total_cases += cases
        total_inputs += checked
        print(f"s={s} v=1..{limit} layouts={cases} inputs={checked}")
    print("Total layouts", total_cases, "word checks", total_inputs)
    print("One middle mark, base 3. Large rows count probes without enumeration.")
    print("h   closed grid optimum    real lower    lifted construction")
    for h in (1, 2, 3, 8, 16, 32, 64, 128, 256, 512, 1024):
        v = 2*h+1
        _, tests = build(3, v, {h}, 1, True)
        assert h+1 <= len(tests) <= 4 + cost(3, h+1)
        print(f"{h:4d} {v:10d} {h+1:20d} {len(tests):16d}")


if __name__ == "__main__":
    main()
