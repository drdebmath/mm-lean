"""Abstract check of the general-f argument. Two correct oblivious robots (one colour), any number
of crashed robots outside a long empty arc I. Depth 0 = outside I or on its boundary, depth d >= 1
inside. A robot at depth <= 1 may see crashed robots, so its move is left arbitrary (to any depth
within one step, staying >= 0). A robot at depth >= 2 sees at most the other correct robot, so its
view is 1.0.0 (alone), 1.0.1 (other robot adjacent) or 2.0.0 (both on its node), and it follows the
table; on a symmetric view with 'move' the adversary sends it one step shallower.
Report, for each of the 12 tables on these three views, the deepest reachable depth."""
import itertools
K = 12
def moves(t, x, y):
    """possible new depths of the robot at x (other robot at y)."""
    if x <= 1: return {d for d in (x - 1, x, x + 1) if d >= 0}
    if x == y:                       # tower, nobody adjacent (y >= 2)
        return {x} if t['200'] == 'S' else {x - 1}
    if abs(x - y) == 1:              # 1.0.1, the other robot on one side
        d = t['101']
        if d == 'S': return {x}
        away = x + (x - y)           # A: towards the emptier side
        return {away} if d == 'A' else {y}
    return {x} if t['100'] == 'S' else {x - 1}
worst = 0
for a, b, c in itertools.product('SM', 'SM', 'SAB'):
    t = {'100': a, '200': b, '101': c}
    seen = {(0, 0)}; st = [(0, 0)]; m = 0
    while st:
        x, y = st.pop(); m = max(m, x, y)
        for nx in moves(t, x, y):
            for ny in moves(t, y, x):
                s = (min(nx, K), min(ny, K))
                if s not in seen: seen.add(s); st.append(s)
    worst = max(worst, m)
    print(t, 'deepest:', m)
print('worst over all tables:', worst)
