#!/usr/bin/env python3
"""Sharp recurrent windows by a finite directed graph on open grid cells.

An edge goes from a candidate later reading to its earlier B-fold image.
Only recurrent components count. Labels are genuine base-B digits.
"""
from check_middle_sampling import stages, refine, union, worst, TABLE
from fractions import Fraction as Q
from math import gcd
from collections import deque
from itertools import product, chain

if not __debug__:
    raise SystemExit("Assertions must be enabled")


def graph(row,S,B):
    if S%B:
        row=[(a*B,b*B) for a,b in row]
        S*=B
    V={i for a,b in row for i in range(a,b)}
    adj={i:tuple(j for t in range(B) if (j:=(B*i+t)%S) in V) for i in V}
    return S,adj


def scc(adj):
    # Two finite graph traversals, with explicit stacks.
    inv={i:[] for i in adj}
    for i,out in adj.items():
        for j in out:
            inv[j].append(i)
    done=set()
    order=[]
    for i in adj:
        if i in done:
            continue
        stack=[(i,False)]
        while stack:
            j,pop=stack.pop()
            if pop:
                order.append(j)
            elif j not in done:
                done.add(j)
                stack.append((j,True))
                stack.extend((t,False) for t in adj[j])
    done.clear()
    comps=[]
    for i in reversed(order):
        if i in done:
            continue
        stack=[i]
        done.add(i)
        comp=set()
        while stack:
            j=stack.pop()
            comp.add(j)
            for t in inv[j]:
                if t not in done:
                    done.add(t)
                    stack.append(t)
        if len(comp)>1 or i in adj[i]:
            comps.append(comp)
    return comps


def cycles(adj,C):
    # Give either the unique cycle or two return loops at a common vertex.
    vertex=max(sorted(C),key=lambda v:sum(t in C for t in adj[v]))
    starts=[t for t in adj[vertex] if t in C][:2]
    assert starts
    out=[]
    for u in starts:
        prev={u:None}
        queue=deque([u])
        while vertex not in prev:
            w=queue.popleft()
            for t in adj[w]:
                if t in C and t not in prev:
                    prev[t]=w
                    queue.append(t)
        path=[]
        cur=vertex
        while cur!=u:
            path.append(prev[cur])
            cur=prev[cur]
        path.append(vertex)
        path=path[::-1]
        assert len(set(path))==len(path)
        assert all(t in adj[i] for i,t in zip(path,path[1:]+[path[0]]))
        out.append(path)
    return out


def label(i,S,B):
    return i*B//S


def classify(row,S,B):
    S,A=graph(row,S,B)
    records=[]
    for C in scc(A):
        paths=cycles(A,C)
        edges=sum(t in C for i in C for t in A[i])
        assert (edges>len(C))==(len(paths)>1)
        words=[tuple(label(i,S,B) for i in path) for path in paths]
        if len(paths)==1:
            assert len(paths[0])==len(C)
        records.append((len(C),edges,words,paths))
    branching=any(e>v for v,e,w,c in records)
    nonordinary=branching or any(set(w[0]) not in [{0},{B-1}] for v,e,w,c in records)
    return S,A,records,branching,nonordinary


def survey():
    for p,r in TABLE:
        print("p,r =",p,r)
        for w,S,row in stages(p,r,TABLE[p,r][0]):
            m,A,rec,br,no=classify(row,S,2*p)
            print(w,len(A),"branch",br,"nonint",no,"recurrent",
                  [(v,e,words) for v,e,words,_ in rec][:8])
            if not br:
                break



# p,r -> least step w, multiplier for a batch, number of additional
# positions on the diagonal, exact distance bound, counterexample block.
SHARP={(3,3):(2,2,0,Q(2,27),1),(3,4):(4,6,0,Q(1,48),2),
       (5,3):(5,15,4,Q(1,125),25),(5,4):(5,15,4,Q(321,40000),25),
       (5,5):(5,15,4,Q(201,25000),25)}


def direct_bad(p,r,a,b):
    """Independent of the intersection algorithm. Each target preimage
    has endpoints on the S-grid, so testing one interior point is exact.
    """
    S=r*2**a*p**b
    factors=[2**i*p**j for i in range(a+1) for j in range(b+1)]
    intervals=[S//(r*k) for k in factors]
    assert all(z*r*k==S for k,z in zip(factors,intervals))
    mask=2**r-1
    out=set()
    for i in range(S):
        seen=0
        for z in intervals:
            seen |= 1 << ((i//z)%r)
            if seen==mask:
                break
        if seen!=mask:
            out.add(i)
    return out


def trim(G):
    """Finite paths through a vertex, with one more neighbor on both sides."""
    V=set(G)
    data=[len(V)]
    while True:
        W={j for i in V for j in G[i]} & {i for i in V if V.intersection(G[i])}
        assert W<=V
        if W==V:
            return V,data
        V=W
        data.append(len(V))


def check_block(A,S,B,k):
    """Inverse edges beginning at zero, with k written least digit first."""
    q=k
    i=0
    out=[0]
    assert 0 in A and 0 in A[0]
    for _ in range(100):
        q,digit=divmod(q,B)
        j=(i+S*digit)//B
        assert j in A and i in A[j] and label(j,S,B)==digit
        i=j
        out.append(j)
        if q==0 and i==0:
            return out
    raise AssertionError("no return to vertex zero")


def test_sharp(p,r):
    B=2*p
    w,D,L,bound,k=SHARP[p,r]
    stages_list=list(stages(p,r,w))
    for j in (w-1,w):
        _,S,row=stages_list[j]
        M,A,rec,br,no=classify(row,S,B)
        assert S==M and S==r*B**j
        assert set(A)==direct_bad(p,r,j,j)
        assert br==(j==w-1)
        if j==w-1:
            path=check_block(A,S,B,k)
            print("p,r",p,r,"smaller w",j,"S",S,"k",k,"loop",path)
            continue
        V,data=trim(A)
        assert V=={u for _,_,_,paths in rec for path_ in paths for u in path_}
        assert all((set(A[i])&V)=={i} for i in V)
        assert no==(p==5)
        assert {label(i,S,B) for i in V}==({0,5} if p==3 else {0,3,6,9})
        print("p,r,w",p,r,w,"S",S,"pruning",data,"survivors",sorted(V))
        # Start at the latest position and push back to the earliest one.
        U=set(A)
        sizes=[len(U)]
        for _ in range(L):
            U={j for i in U for j in A[i]}
            sizes.append(len(U))
        intervals=[(i,i+1) for i in sorted(U)]
        mx=Q(worst(intervals,S,D)[0],2*S)
        assert mx==bound and (B+1)*bound<1
        # A second bound using the circle norm at the two endpoints.
        actual=0
        for x,y in intervals:
            n=(D*x+S//2)//S
            actual=max(actual,abs(D*x-n*S),abs(D*y-n*S))
        assert Q(actual,S)==mx
        print("bad run counts",sizes,"D",D,"max",bound)
        counts={i:1 for i in A}
        totals=[]
        for t in range(1+2*len(A)):
            totals.append(sum(counts.values()))
            nxt={i:0 for i in A}
            for i,neighbors in A.items():
                for j in neighbors:
                    nxt[j]+=counts[i]
            if counts==nxt:
                break
            counts=nxt
        else:
            raise AssertionError("no stable vector")
        print("bad word counts",totals,"stable after",t,"max per starting cell",max(counts.values()))


if __name__=="__main__":
    for p,r in SHARP:
        test_sharp(p,r)
    print("recurrent upper bounds and smaller counterexamples verified")
