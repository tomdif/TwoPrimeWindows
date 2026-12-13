#!/usr/bin/env python3
"""Compute the eventual exact test for rectangular windows of powers.

For each target use an oriented open arc in turns on R/Z. The endpoints
are rational and equal endpoints mean the whole circle minus one point.
The result has no approximation or user-chosen precision parameter.
"""
from fractions import Fraction as Q
from math import lcm
from itertools import count, product
from check_middle_sampling import union, intersection, refine, worst
from check_window_law import SPECS

if not __debug__:
    raise SystemExit("Enable Python assertions")


def start_rows(arcs):
    arcs = [(Q(a) % 1, Q(b) % 1) for a,b in arcs]
    M = lcm(*(t.denominator for arc in arcs for t in arc))
    out = []
    for a,b in arcs:
        # Use both representatives of zero whenever zero belongs.
        l,r = int(M*a),int(M*b)
        if l < r:
            row = [(0,l),(r,M)]
        elif r==0:
            row = [(0,l),(M,M)]
        else:
            row = [(r,l)]
        out.append(row)
    return out,M


def orbit_grid(rows,m,d,p):
    out = []
    for row in rows:
        pts=set()
        for l,r in row:
            pts.update(j%d for j in range((l*d+m-1)//m, r*d//m+1))
        while True:
            keep={j for j in pts if 2*j%d in pts and p*j%d in pts}
            if keep==pts:
                break
            pts=keep
        out.append({Q(j,d) for j in pts})
    return out


def locate(rows,m,d,orbits,b):
    """Assign one center to each interval, tracking the target label."""
    state={}
    for i,(row,F) in enumerate(zip(rows,orbits)):
        for z in F:
            state[i,int(z*d)]=[]
        for l,r in row:
            c=(2*d*l+m)//(2*m)
            y,z=d*l-c*m,d*r-c*m
            if (b+1)*max(abs(y),abs(z))>=m or Q(c,d)%1 not in F:
                return None
            state[i,c%d].append((y,z))
    return {k:union(sorted(v)) for k,v in state.items()}


def update(state,d,g):
    return {(i,c):intersection([(g*x,g*y) for x,y in v],state[i,(g*c)%d])
            for (i,c),v in state.items()}


def freeze(state):
    return tuple(sorted((k,tuple(row)) for k,row in state.items()))


def flattened(state):
    return union(sorted(x for row in state.values() for x in row))


def radius(shape):
    return max((abs(z) for seg in shape for z in seg),default=0)


def dyadic_inside(shape):
    # Equivalent to Y/2 subset Y, without fractions.
    return intersection(shape,[(2*x,2*y) for x,y in shape])==shape


def compute(p,arcs,verify=False):
    """Return M, d, stable radius, first certified square width, cycle length."""
    assert p>1 and p & (p-1)  # Exactly excludes powers of two.
    b=2*p
    rows,M=start_rows(arcs)
    m=M
    orbits=None
    for w in count():
        if orbits is None:
            # Dovetail over d and width until one test succeeds.
            E=union(sorted(x for row in rows for x in row))
            c=next((t for t in range(1,2**w+1)
                    if not E or worst(E,m,t)[0]*(b+1)<2*m),None)
            if c is not None:
                orbits=orbit_grid(rows,m,c,p)
                d=lcm(*(z.denominator for F in orbits for z in F))
        if orbits is not None:
            state=locate(rows,m,d,orbits,b)
            if state is not None:
                break
        rows,m=refine(*refine(rows,m,2),p)
    assert m==M*b**w
    seen={}
    last=None
    while freeze(state) not in seen:
        seen[freeze(state)]=w
        shape=flattened(state)
        assert last is None or intersection(shape,last)==shape
        last=shape
        nxt=update(update(state,d,2),d,p)
        assert nxt==update(update(state,d,p),d,2)
        if verify:
            # Compare the two one-coordinate moves and the diagonal move
            # with independent computations in the original circle.
            for g in (2,p):
                rr,mm=refine(rows,m,g)
                assert locate(rr,mm,d,orbits,b)==update(state,d,g)
            rows,m=refine(*refine(rows,m,2),p)
            assert locate(rows,m,d,orbits,b)==nxt
        state=nxt
        w+=1
    at=seen[freeze(state)]
    assert flattened(state)==last and dyadic_inside(last)
    assert flattened(update(state,d,2))==last
    assert flattened(update(state,d,p))==last
    return M,d,radius(last),at,w-at


def ok(params,p,i,j,D):
    """Exact answer within the certified quadrant of the rectangle."""
    M,d,H,start,period=params
    assert D>0 and i>=start and j>=start
    return D%d==0 and (2*p+1)*(D//d)*H < M*2**i*p**j


def test_examples():
    for (p,r),(_,d,Z,_) in SPECS.items():
        arcs=[(Q(i,r),Q(i+1,r)) for i in range(r)]
        params=compute(p,arcs,True)
        print("p,r",p,r,"M,d,H,start,period",params)
        assert params[:3]==(r,d,d*Z)
        W=params[3]
        rows,m=start_rows(arcs)
        for _ in range(W):
            rows,m=refine(*refine(rows,m,2),p)
        for a,b in product((0,1,2),repeat=2):
            S,M=rows,m
            for g in [2]*a+[p]*b:
                S,M=refine(S,M,g)
            row=union(sorted(z for sub in S for z in sub))
            k=(M-1)//((2*p+1)*d*Z)
            for D in (1,d-1,d,d*k,d*k+1,d*k+d):
                assert ok(params,p,W+a,W+b,D)==(worst(row,M,D)[0]*(2*p+1)<2*M)
    for p,arcs in [(3,[(Q(1,3),Q(2,3))]), (3,[(0,0)]),
                   (3,[(Q(2,3),Q(1,3))]), (3,[(Q(1,7),Q(4,7))]),
                   (5,[(Q(1,8),Q(7,8)),(Q(8,9),Q(1,4))]),
                   (3,[(Q(3,17),Q(1,17))]), (6,[(0,Q(2,3))])]:
        print("arcs",p,[(str(a),str(b)) for a,b in arcs],compute(p,arcs,True))
    print("all rectangle checks passed")


if __name__=="__main__":
    test_examples()
