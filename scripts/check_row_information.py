#!/usr/bin/env python3
"""Exhaustive finite checks for branching and rational first visits."""
from math import gcd


def passes(a, q, s=3):
    return s * min(a % q, (-a) % q) <= q


def degree(s, c, r):
    return 1 + r // (s * c) + (r - 1) // (s * c)


def check_degrees():
    trials = 0
    for s in range(3, 10):
        for c in (1, 2, 3, 4, 8):
            for r in range(1, 4 * s * c + 2):
                for n in (s+1, 3*s, 3*s+1):
                    for a in (-((n-1)//s), -1, 1, (n-1)//s):
                        assert 0 < s * abs(a) < n
                        # Direct enumeration of centered representatives.
                        children = [b for b in range(-(r*n//s), r*n//s+1)
                                    if not (b-a) % (c*n) and s*abs(b) < r*n]
                        assert 0 not in children
                        assert len(children) == degree(s, c, r)
                        if r == s * c:
                            assert sorted(children) == sorted([a, a-c*n if a>0 else a+c*n])
                        trials += 1
    print("exact child counts", trials)


def endpoints(B, C):
    assert B >= 2 and not B % 2 and C > 0 and C & (C-1) == 0 and B < 3*C
    if B % 3:
        return [], []
    D = [C >> i for i in range(gcd(B, C).bit_length())]
    U = sorted(x for d in D for x in (d, 3*C-d) if x < B)
    assert len(U) == len(set(U))
    return D, U


def predicted(B, C, n):
    """All residues missing the open middle on rows zero through n."""
    if n == 0:
        return {0}
    D, U = endpoints(B, C)
    q = C * B**n
    out = {0}
    for k in range(1, n+1):
        for b in (D if k == n else U):
            a = b * (B**k // 3)
            out.update((a, (-a) % q))
    assert len(out) == 1 + 2*len(D) + 2*(n-1)*len(U)
    return out


def step(B, C, n, previous):
    """All B lifts of every survivor. Test only literal remainders."""
    old = C * B**(n-1)
    moduli = [2**i * B**n for i in range(C.bit_length())]
    return {r + a*old for r in previous for a in range(B)
            if all(passes(r + a*old, m) for m in moduli)}


def check_finite():
    counts = lifts = 0
    for B in range(2, 51, 2):
        for j in range(10):
            C = 1 << j
            if B >= 3*C:
                continue
            survivors = {a for a in range(C) if all(passes(a, 1 << i) for i in range(j+1))}
            assert survivors == predicted(B, C, 0)
            for n in range(1, 11):
                lifts += len(survivors) * B
                survivors = step(B, C, n, survivors)
                assert survivors == predicted(B, C, n), (B, C, n, survivors)
                counts += 1
    print("exact initial strip survivor sets", counts, "candidate lifts", lifts)
    for B,C in ((6,4),(6,8),(6,16),(18,8),(24,16),(10,4)):
        D,U = endpoints(B,C)
        print((B,C), "last", D, "earlier", U, "counts", [len(predicted(B,C,n)) for n in range(1,6)])


def hit(B,C,u,f,k,strict=False):
    # Test u/f at each actual modulus, using a modular inverse.
    for h in range(C.bit_length()):
        m = 2**h * B**k
        a = (u * pow(f, -1, m)) % m
        v = 3 * min(a, m-a)
        if v > m or (strict and v == m):
            return True
    return False


def check_heights():
    samples = runs = 0
    for B in range(2, 33, 2):
        for j in range(9):
            C = 1 << j
            if B >= 3*C:
                continue
            c = C // gcd(C,B)
            for k in range(1, 8):
                u, f = C * B**k, B+1
                assert gcd(u,f) == gcd(B,f) == 1
                assert not any(hit(B,C,u,f,i) for i in range(k+1))
                samples += 1
                if B%3 == 0 and c < B:
                    u, f = c * B**k // 3, 1+3*(C//c)*B**k
                    assert gcd(u,f) == gcd(B,f) == 1
                    assert not any(hit(B,C,u,f,i) for i in range(2*k+1))
                    assert hit(B,C,u,f,k,strict=True)
                    samples += 1
            for t in range(4):
                bound = 3*C*B**t
                f = bound+1
                while gcd(B,f) != 1:
                    f += 1
                # Keep the period search and the actual moduli modest.
                if f > 2000:
                    continue
                k = 1
                while pow(B, k, f) != 1:
                    k += 1
                k = k * (t+1) - t
                assert all(not hit(B,C,-C,f,i,strict=True) for i in range(k,k+t+1))
                runs += 1
    print("sharp first-visit examples", samples, "late strict runs", runs)


if __name__ == "__main__":
    check_degrees()
    check_finite()
    check_heights()
