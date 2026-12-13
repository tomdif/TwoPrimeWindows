#!/usr/bin/env python3
"""Exact unnormalized exception counts and all infinite rational exceptions.
See WINDOW_LAW.md, equations (3)--(6). No real-number arithmetic.
"""
from fractions import Fraction as Q
from math import gcd, lcm
from itertools import count, product
from check_middle_sampling import union, refine
from check_rectangular_windows import start_rows, orbit_grid, locate, update, compute, freeze, radius, flattened
from check_window_law import SPECS

if not __debug__:
    raise SystemExit("Assertions must be enabled")


def initial(p,arcs,n,d):
    B=2*p
    rows,M=start_rows(arcs)
    orbits=orbit_grid(rows,M,d,p)
    m=M
    for _ in range(n):
        rows,m=refine(*refine(rows,m,2),p)
    state=locate(rows,m,d,orbits,B)
    assert state is not None
    return state,rows


def merged(state):
    out={}
    for (i,c),row in state.items():
        out.setdefault(c,[]).extend(row)
    return {c:union(sorted(row)) for c,row in out.items()}


def direct(rows,M,N):
    # Circle intervals at the original denominator MN.
    E=union(sorted(seg for row in rows for seg in row))
    length=sum(b-a for a,b in E)
    counts={(a+i)%N for x,y in E for a in [((x+M-1)//M)]
            for i in range(y//M-a+1)}
    return length,counts


def report(state,M,d,N):
    """Both the continuous length numerator and the finite residue counts."""
    data={}
    L=0
    for c,row in merged(state).items():
        for a,b in row:
            L+=b-a
            lo=(a+M-1)//M
            lo+=(-c*N-lo)%d
            for ell in range(lo,b//M+1,d):
                assert (c*N+ell)%d==0
                residue=((c*N+ell)//d)%N
                assert residue not in data
                data[residue]=(c,ell)
    return L,data


def actual_rationals(p,r,Z,f):
    """Independent calculation for all r equal open cells.

    All powers N=2^i p^j up to r*Z*f suffice for the initial test.
    Above this bound every remaining reading of u/f is determined by
    N modulo f and the sign of u. Exploit reflection to check u >= 0.
    """
    assert gcd(f,2*p)==1
    limit=r*Z*f
    mask=(1<<r)-1
    small=[]
    for i in count():
        N=2**i
        if N>limit:
            break
        while N<=limit:
            small.append((N,pow(f,-1,N)))
            N*=p
    small.sort()
    group={1%f}
    while True:
        nxt=group|{g*i%f for g in group for i in [2,p]}
        if nxt==group:
            break
        group=nxt
    large={}
    for v in range(f):
        # Positive shift strictly to the right of (-u/N mod f)/f.
        seen=0
        for g in group:
            seen |= 1 << (r*((-v*g)%f)//f)
        large[v]=seen
    out={Q(0)}
    for u in range(1,Z*f+1):
        seen=large[u%f]
        for N,inv in small:
            if seen==mask:
                break
            j,rem=divmod(r*(u*inv%N),N)
            if rem:
                seen |= 1 << j
        if seen!=mask:
            out.update((Q(u,f),-Q(u,f)))
    return out


def orbit_pattern(p,arcs,cross=True):
    M,d,H,W,T=compute(p,arcs)
    B=2*p
    e,k=1,0
    while gcd(d//e,B)>1:
        e*=gcd(d//e,B)
        k+=1
    f=d//e
    at=max(W,k)
    N=B**at
    state,rows=initial(p,arcs,at,d)
    start=freeze(state),N%d
    nums=[]
    roots=None
    while True:
        assert radius(flattened(state))==H
        L,data=report(state,M,d,N)
        if cross:
            rawlength,rawpts=direct(rows,M,N)
            assert rawlength*d==L and rawpts==set(data)
        assert (H>0)==(L>0)
        now=set()
        anchors=set()
        for x,(c,ell) in data.items():
            assert ell%e==0
            t=Q(ell,d)
            assert (x* t.denominator-t.numerator)%(N//e)==0
            now.add(t)
            if c%e==0:
                assert (x*t.denominator-t.numerator)%N==0
                anchors.add(t)
        assert now==anchors
        if roots is None:
            roots=now
        assert roots==now
        nums.append((L,len(data)))
        state=update(update(state,d,2),d,p)
        if cross:
            rows,m=refine(*refine(rows,M*N,2),p)
            assert m==M*N*B
        N*=B
        if (freeze(state),N%d)==start:
            break
    assert len(nums)%T==0
    return (M,d,H,at,e,f),nums,roots


def ranges(roots,f):
    a=sorted(int(t*f) for t in roots if t>=0)
    segs=[]
    for x in a:
        if segs and x==segs[-1][1]+1:
            segs[-1][1]=x
        else:
            segs.append([x,x])
    return len(segs),','.join(str(a) if a==b else f'{a}..{b}' for a,b in segs[:12])


def tests():
    for p,r in SPECS:
        arcs=[(Q(i,r),Q(i+1,r)) for i in range(r)]
        (M,d,H,W,e,f),nums,roots=orbit_pattern(p,arcs)
        Z=SPECS[p,r][2]
        assert H==Z*d
        check=actual_rationals(p,r,Z,f)
        assert check==roots, (len(check),len(roots),list(check^roots)[:6])
        print("p r w",p,r,W,"d e f",d,e,f,"cycle (L,C)",nums,"|R_inf|",len(roots),
              "integral",sum(t.denominator==1 for t in roots),
              "nonnegative numerators (segments, first 12)",ranges(roots,f),flush=True)
    for p,arcs in [(3,[(Q(1,3),Q(2,3))]),(3,[(0,0)]),
                   (3,[(Q(2,3),Q(1,3))]),(3,[(Q(1,7),Q(4,7))]),
                   (5,[(Q(1,8),Q(7,8)),(Q(8,9),Q(1,4))]),
                   (3,[(Q(3,17),Q(1,17))]),(6,[(0,Q(2,3))])]:
        params,nums,roots=orbit_pattern(p,arcs)
        print("arcs",p,[(str(a),str(b)) for a,b in arcs],params,nums,len(roots))
    print("exact shadow and residue checks passed")


if __name__=="__main__":
    tests()
