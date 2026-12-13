#!/usr/bin/env python3
"""Threshold calculations and independent return-path checks for W(p,r)."""
from check_middle_sampling import stages
from check_recurrent_windows import classify, trim
from window_size import core, survey


def check_loop(p, r, record):
    """Directly test every vertex and edge in a lower witness."""
    w, S, B = record["side"] - 1, record["S"], 2*p
    if "inverse_loop" in record:
        paths = [[0, 0], record["inverse_loop"][::-1]]
    else:
        paths = record["two_loops"]
    assert paths[0][0] == paths[1][0] and paths[0][1] != paths[1][1]
    for path in paths:
        assert path[0] == path[-1]
        for i, j in zip(path, path[1:]):
            assert (j-i*B) % S < B
            # Evaluate the interior midpoint of this cell, independently
            # of how the algorithm constructs its intervals.
            labels = {(((2*i+1)*2**a*p**b*r)//(2*S)) % r
                      for a in range(w+1) for b in range(w+1)}
            assert len(labels) < r


def verify(p, r, target):
    records = list(survey(p,r))
    end = records[-1]
    assert not end["branch"] and end["side"] == target
    check_loop(p,r,records[-2])
    # Independent unpruned traversal at the threshold. Compare the exact
    # vertices of the pruned graph at small sizes too.
    B = 2*p
    for w,S,row in stages(p,r,target-1):
        if w != target - 1:
            continue
        assert S % B == 0
        _,adj,cycles,branching,_ = classify(row,S,B)
        assert not branching
        assert all(v==e for v,e,_,_ in cycles)
        assert sorted((v,e) for v,e,_,_ in cycles) == end["cycles"]
        assert len(adj)==end["bad"]
        if len(adj) <= 30000:
            V,steps = trim(adj)
            tr,seq = core([(a,b) for a,b in row if a<b],S,B)
            assert V == {i for a,b in tr for i in range(a,b)}
            assert steps == seq == end["pruning"]
        print("p,r", p,r, "side", target, "bad", len(adj),
              "pruned", end["pruning"][-1], "cyclic components", len(cycles))


def main():
    expected = {3:[2,3,5,9,9,11,11], 5:[3,6,6,6], 7:[3,8,8],
                11:[3,5,5], 13:[3,12]}
    for p, sides in expected.items():
        for r, side in enumerate(sides,start=2):
            verify(p,r,side)
    tested = []
    for p in range(3, 32, 2):
        w = 1
        while 4**w < p:
            w += 1
        records = list(survey(p, 2))
        assert records[-1]["side"] == w+1
        check_loop(p,2,records[-2])
        tested.append(p)
    print("two halves, all odd factors tested", tested)


if __name__ == "__main__":
    main()
