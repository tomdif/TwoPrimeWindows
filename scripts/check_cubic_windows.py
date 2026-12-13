#!/usr/bin/env python3
"""Explicit cubic example. Verify actual integer residues without a graph search."""

P, B, M, W, R = 11, 22, 21, 4, 4
S = R * B**W
MULTIPLIERS = [2**i * P**j for i in range(W+1) for j in range(W+1)]


def hit(num, den):
    # Each boundary lies on the S-grid. We still test the circle directly.
    labels = set()
    for scale in MULTIPLIERS:
        j, rem = divmod(((scale*num) % den)*R, den)
        assert rem != 0
        labels.add(j)
    return len(labels) == R


def verify_cells():
    part1 = [6, 0, 0, 85184, 131648, 133760, 133856, 133860, 133860]
    part2 = [304228, 311972, 312324, 312340, 312341, 312341, 14197]
    path = part1+part2
    word = [0, 0, 2]+[3]*5+[7]*6+[0]
    assert len(word)+1 == len(path)
    for n, state in enumerate(path):
        assert hit(2*state+1, 2*S) == (n in (0, len(path)-1))
        if n:
            assert state == (path[n-1]+S*word[n-1])//B
    digits = [0, 11, 1, 0, 0, 0]
    assert sum(d*B**i for i,d in enumerate(digits)) == 6*B**6//S == 726
    for state in [0,S-1]:
        for d in digits:
            state = (state+S*d)//B
        assert state == 6
    print("entry, three loops, both connections, exit and six reset digits verified")


def centered(a, q):
    v = M*a % q
    return v-q if 2*v >= q else v


def examples(repeats=3):
    s = n = 7
    den = B**n
    num = 6*den//S+1
    assert num == 15973
    for turn in range(repeats):
        assert n == s and S*num//den == 6 and hit(num, den)
        assert centered(num, den) == centered(num, den//B**2)
        assert centered(num, den) != centered(num, den//B**3)
        changes = [s-2]
        successes = [s]

        def step(d):
            nonlocal num, den, n
            old = centered(num, den)
            num += d*den
            den *= B
            n += 1
            if centered(num, den) != old:
                changes.append(n)
            if hit(num, den):
                successes.append(n)

        for _ in range(s):
            step(0)
        step(2)
        for _ in range(2*s-1):
            step(3)
        for _ in range(4*s):
            step(7)
        step(0)
        assert n == 8*s+1
        assert successes == [s, 8*s+1]
        assert changes == [s-2, 2*s+1, 2*s+2, 4*s+1, 8*s+1]
        print("s", s, "hits", successes, "changes", changes)
        for d in [0, 11, 1, 0, 0, 0]:
            step(d)
        s = 8*s+7
    print("next start", s)


if __name__ == "__main__":
    verify_cells()
    examples()
