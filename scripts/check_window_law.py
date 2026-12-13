#!/usr/bin/env python3
"""Exact certificates for Theorem J in paper/windows.tex.
Integer grids and rational endpoints only. The proof of necessity for
unbounded multipliers uses the ladder argument, not a finite D search.
"""
from fractions import Fraction as Q
from itertools import product
from math import lcm
from check_middle_sampling import stages, worst, verify_witness, union

if not __debug__:
    raise SystemExit("Assertions must be enabled")

# r equal cells. For the first successful w and every w above it, a
# certificate is equivalent to d | D and (B+1) D Z < r B^w.
SPECS = {(3,3):(4,6,12,(1,2,12)),
         (3,4):(7,48,144,(1,6,36,144)),
         (5,3):(9,120,32,(1,2,16,32)),
         (5,4):(9,120,48,(1,6,48)),
         (5,5):(12,120,32000,(1,8,80,800,8000,32000))}
ORBIT = {(3,3):(6,), (3,4):(48,), (5,3):(8,15), (5,4):(8,15), (5,5):(8,15)}


def floor_divisor(p,r,w):
    if (p,r)==(5,5):
        if w==12:
            return 3000
        if w==13:
            return 600
    return SPECS[p,r][1]


def invariant_denominator(p,r):
    """All 2,p descendants miss the same open cell."""
    denominators = ORBIT[p,r]
    for d in denominators:
        orb = {1}
        while True:
            closed = orb | {i*t % d for t in orb for i in (2,p)}
            if closed == orb:
                break
            orb = closed
        assert all(r*z <= (r-1)*d for z in orb), (p,r,d,orb)
    d = lcm(*denominators)
    assert d==SPECS[p,r][1]
    return d


def verify_chain(p,r,zs):
    """Every point z/(r B^w) in the ladder misses the last cell, all w."""
    assert zs[0]==1
    assert all(x<y<=2*p*x for x,y in zip(zs,zs[1:]))
    for z in zs:
        # For T >= z the fraction z/(r*T) already lies in [0,1/r].
        for i,j in product(range(z.bit_length()), repeat=2):
            t = 2**i*p**j
            assert z % (r*t) <= (r-1)*t, (p,r,z,i,j)


def forced_for_last(p,r):
    # At widths 12 and 13, 13/200 is an extra point. With D=120 h,
    # ||D * 13/200|| = ||h/5||, forcing 5|h. Use 1/1000 for the next 5.
    if (p,r)!=(5,5):
        return
    assert 4 in verify_witness(p,r,13,Q(13,200))
    assert 4 in verify_witness(p,r,12,Q(1,1000))
    assert 120*Q(13,200)%1==Q(4,5)
    assert 600*Q(1,1000)%1==Q(3,5)
    for a in (3,4):
        assert all(min((a*i)%5,(-a*i)%5)*11 >= 5 for i in range(1,5))


def lower_witness(p,r,j,m,row,d):
    """Prove no multiplier can work at j. Return a chain of rational points."""
    b=2*p
    # The first component is [0,z/m], so D*z/m < 1/(b+1) is necessary.
    assert row[0][0]==0
    z=row[0][1]
    assert z>0 and d*z*2 < m
    pts = {min(x*d%m,-x*d%m):x for seg in row for x in seg}
    prev=d*z
    out=[(prev,z)]
    while prev*(b+1)<m:
        nxt = max(t for t in pts if t<=b*prev)
        assert prev<nxt
        out.append((nxt,pts[nxt]))
        prev=nxt
    for a,x in out:
        assert verify_witness(p,r,j,Q(x,m))
        assert min(x*d%m,-x*d%m)==a
    assert out[-1][0]*(b+1)>=m
    return out


def proof(p,r):
    start,d,Z,zs=SPECS[p,r]
    b=2*p
    assert invariant_denominator(p,r)==d
    assert Z==zs[-1]
    verify_chain(p,r,zs)
    forced_for_last(p,r)
    threshold = 14 if r==5 else start
    for j,m,row in stages(p,r,threshold):
        if j==start-1:
            cert=lower_witness(p,r,j,m,row,d)
            print("impossible p,r,w =",p,r,j,"M",m,"pairs (distance numerator,witness numerator)",cert)
        if j>=start:
            D=floor_divisor(p,r,j)
            mx,z=worst(row,m,D)
            assert mx*(b+1)<2*m
            assert mx==2*D*Z and z==Q(Z,m)
            assert verify_witness(p,r,j,z)
            count=(m-1)//((b+1)*D*Z)
            print("works p,r,w =",p,r,j,"D0",D,"max",Q(mx,2*m),"number of valid multipliers",count)
            for k in [1,count]:
                assert worst(row,m,k*D)[0]*(b+1)<2*m
            assert worst(row,m,(count+1)*D)[0]*(b+1)>=2*m
    return threshold

if __name__=="__main__":
    for p,r in SPECS:
        proof(p,r)
    print("all exact width certificates checked")
