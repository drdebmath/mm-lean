"""Two-sided version of search/depth_abstract.py, used by crash-terminating.md (Lemma D).
Two correct one-colour robots, a long empty arc I (>= 2K+1 nodes), every other robot always
outside I. A robot is (side, depth): depth 0 = outside I (it may then re-enter I at either end,
so side is free), depth >= 1 = inside I at that distance from the end 'side'. Robots at depth <= 1
move arbitrarily (one step). A robot at depth >= 2 sees only the other correct robot, and only
if that robot is on the same side at depth difference <= 1. Views 1.0.0, 2.0.0, 1.0.1 follow the
table; on a symmetric view with 'move' the adversary sends the robot one step shallower.
Reports, for all 12 tables, the deepest depth reached from both robots outside I."""
import itertools
K = 12
def moves(t, a, b):
    (s, x), (r, y) = a, b
    if x == 0: return {(0, 0), (0, 1), (1, 1)}      # stay outside, or enter at either end
    if x == 1: return {(0, 0), (s, 1), (s, 2)}      # arbitrary one-step move
    same = (s == r and y >= 1)
    if same and x == y:
        return {(s, x)} if t['200'] == 'S' else {(s, x - 1)}
    if same and abs(x - y) == 1:
        d = t['101']
        if d == 'S': return {(s, x)}
        return {(s, x + (x - y))} if d == 'A' else {(s, y)}
    return {(s, x)} if t['100'] == 'S' else {(s, x - 1)}
worst = 0
for a, b, c in itertools.product('SM', 'SM', 'SAB'):
    t = {'100': a, '200': b, '101': c}
    start = ((0, 0), (0, 0)); seen = {start}; st = [start]; m = 0
    while st:
        p, q = st.pop(); m = max(m, p[1], q[1])
        for np_ in moves(t, p, q):
            for nq in moves(t, q, p):
                s = ((np_[0], min(np_[1], K)), (nq[0], min(nq[1], K)))
                if s not in seen: seen.add(s); st.append(s)
    worst = max(worst, m)
    print(t, 'deepest:', m)
print('worst over all tables:', worst)
