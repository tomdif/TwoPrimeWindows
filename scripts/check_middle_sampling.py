#!/usr/bin/env python3
"""Closed interval arithmetic for Two Primes and the Middle Third, pp. 4 and 7.
All endpoints in a row are integer numerators with a shared denominator.
Closed singleton intervals and both copies of zero on [0,1] are retained.
"""
from fractions import Fraction as Q
from itertools import chain, product
from math import gcd, lcm

if not __debug__:
    raise SystemExit("Assertions must be enabled")

TABLE = {(3,3):(4,6,Q(1,54)), (3,4):(7,48,Q(1,162)),
         (5,3):(9,120,Q(1,781250)), (5,4):(9,120,Q(9,6250000)),
         (5,5):(13,600,Q(3,7812500))}


def union(parts):
    out = []
    for x,y in parts:
        assert x <= y
        if out and out[-1][1] >= x:
            a,b = out[-1]
            assert a <= x
            out[-1] = (a,max(b,y))
        else:
            out.append((x,y))
    return out


def intersection(u,v):
    i = j = 0
    out = []
    while i<len(u) and j<len(v):
        a,b = u[i]
        c,d = v[j]
        if a <= d and c <= b:
            out.append((max(a,c), min(b,d)))
        if b<=d:
            i += 1
        if d<=b:
            j += 1
    return union(out)


def refine(cells, den, m):
    # Intersect F with [m]^{-1}F. Both are expressed at denominator m*den.
    rows = []
    for row in cells:
        current = [(m*x,m*y) for x,y in row]
        inverse = union((x+k*den,y+k*den) for k in range(m) for x,y in row)
        rows.append(intersection(current,inverse))
    return rows, den*m


def stages(p,r,w):
    cells = [[(0,i),(i+1,r)] for i in range(r)]
    den = r
    for j in range(w+1):
        assert den == r*(2*p)**j
        yield j,den,union(sorted(chain.from_iterable(cells)))
        if j != w:
            cells,den = refine(cells,den,2)
            cells,den = refine(cells,den,p)


def worst(row, den, d):
    """Return twice the maximum distance, scaled by den, and a witness."""
    best = -1
    arg = None
    for x,y in row:
        u,v = d*x,d*y
        k = (2*u+den)//(2*den)
        if 2*v >= (2*k+1)*den:
            return den, Q(2*k+1,2*d)
        for t in (x,y):
            delta = 2*abs(t*d-k*den)
            if delta>best:
                best = delta
                arg = t
    return best, Q(arg,den)


def verify_witness(p,r,w,z):
    """Return the missed cells by direct evaluation on the supplied point."""
    missed = set(range(r))
    for i,j in product(range(w+1),repeat=2):
        u = (z*(2**i*p**j) % 1)*r
        if u.denominator != 1:
            missed.discard(u.numerator//u.denominator)
    return missed


def analyze(p,r,report=False):
    w,d,target=TABLE[p,r]
    for j,den,row in stages(p,r,w):
        mx,z = worst(row,den,d)
        assert verify_witness(p,r,j,z)
        val = Q(mx,2*den)
        assert val == min((d*z)%1,(-d*z)%1)
        if report or j>=w-1:
            print("p,r,w",p,r,j,"pieces",len(row),"singletons",sum(x==y for x,y in row),
                  "max",val,"at",z,"first endpoint",row[0][1],"den",den)
        if j==w:
            assert val==target and val < Q(1,2*p+1)


def schedule(N=100):
    base=1
    slot=0
    for k in range(1,N+1):
        assert all(base%i==0 for i in range(1,k))
        for h in range(k):
            q=base*2**h
            assert 2**slot <= q < 2**(slot+1)
            slot+=1
        step=k*((2**k+k-1)//k)
        assert step%k==0 and 2**k<=step<=2**k+k-1 and 1+step <= 3*2**(k-1)
        base*=step
        if k>=4:
            assert 2**k*base+2*(k+1)*2**slot <= 2*2**(slot+k)
    print("schedule rows",N,"individual probes",slot)


if __name__=="__main__":
    schedule()
    for p,r in TABLE:
        analyze(p,r)
    print("all five stated maxima checked exactly")
