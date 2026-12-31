# Is there ANY rule (oblivious, no multiplicity detection, a function of the occupancy view in the
# robot's frame) gathering the given starts on the n-ring under every RR order, the adversary
# choosing the frame (orientation) at every activation?  Lazy backtracking over rule values.
import itertools, sys
sys.setrecursionlimit(200000)
n = int(sys.argv[1]); starts = eval(sys.argv[2])
k = len(starts[0])
def view(conf, x, o):
    occ = set(conf)
    return tuple(1 if (x + o * z) % n in occ else 0 for z in range(1, n))
MOVES = (0, 1, -1)
def solve():
    rule = {}
    games = [(s, p) for s in starts for p in itertools.permutations(range(k))]
    # gathered view must be stay
    rule[tuple([0] * (n - 1))] = 0
    def check():
        # returns (ok, needed_view): run all games; if a needed view is unassigned, return it
        for s, perm in games:
            memo = {}; stack = set()
            res = explore(s, perm, (tuple(s), 0), memo, stack)
            if res is not True: return res
        return True
    def explore(s, perm, state, memo, stack):
        conf, ph = state
        if len(set(conf)) == 1: return True
        if state in memo: return True
        if state in stack: return False
        stack.add(state)
        j = perm[ph]; x = conf[j]
        for o in (1, -1):
            v = view(conf, x, o)
            if v not in rule:
                stack.discard(state); return ("need", v)
            y = (x + o * rule[v]) % n
            c2 = list(conf); c2[j] = y
            r = explore(s, perm, (tuple(c2), (ph + 1) % k), memo, stack)
            if r is not True:
                stack.discard(state); return r
        stack.discard(state); memo[state] = True
        return True
    nodes = [0]
    def bt():
        nodes[0] += 1
        r = check()
        if r is True: return True
        if r is False: return False
        v = r[1]
        for m in MOVES:
            rule[v] = m
            if bt(): return True
        del rule[v]
        return False
    ok = bt()
    return ok, rule, nodes[0]
ok, rule, cnt = solve()
print("solvable" if ok else "UNSOLVABLE", "search nodes", cnt)
if ok: print(rule)
