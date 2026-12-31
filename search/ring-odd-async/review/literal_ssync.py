"""Referee: a hand-checkable SSYNC counterexample to the LITERAL line 23,
for every odd n >= 9: start {1,3,5,7}; round 1 activates the robots on 1 and
3 (both move to 2); round 2 activates the robot on 5 (moves to 6).  The
result (tower on 2, singles on 6 and 7) is terminal."""
from indep import decide, occ_of
for n in range(9, 41, 2):
    p = [1, 3, 5, 7]
    o = occ_of(n, p)
    d = {x: decide(o, x, "literal") for x in p}
    assert d[1] == +1 and d[3] == -1, (n, d)
    assert decide(o, 3, "fixed") == 0 and decide(o, 1, "fixed") == +1
    p = [2, 2, 5, 7]
    o = occ_of(n, p)
    assert decide(o, 5, "literal") == +1
    p = [2, 2, 6, 7]
    o = occ_of(n, p)
    assert all(decide(o, x, v) == 0 for x in p for v in ("literal", "fixed"))
    vis = {1, 3, 5, 7, 2, 6}
    print(n, "terminal; unvisited:", len(set(range(n)) - vis), "nodes")
