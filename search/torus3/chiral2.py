"""The 2-colour chiral algorithms found by search/torus (chiral_found.log), run in the phi=2 torus
model with the four rotations (chirality).  Colours 1, 2 of the log are 0, 1 here."""
import itertools, sys
import a2phi2 as M
DIRS = [(1,0),(0,1),(-1,0),(0,-1)]
def parse(d):
    rules = []
    for (own, e, n, w, s), (m, c) in d.items():
        vis = {}
        for k, x in enumerate((e, n, w, s)):
            if x: vis[DIRS[k]] = x - 1
        rules.append((own - 1, vis, (0, 0) if m is None else DIRS[m], c - 1))
    return rules
ALG = {
 'c111': ({(1, 0, 0, 0, 1): (None, 1), (1, 0, 1, 0, 1): (None, 2), (1, 0, 0, 0, 2): (0, 1), (2, 0, 1, 0, 1): (0, 2), (1, 0, 0, 0, 0): (None, 2), (2, 0, 0, 0, 1): (2, 2), (2, 0, 0, 0, 0): (None, 2), (2, 0, 0, 0, 2): (None, 1), (2, 0, 1, 0, 2): (1, 2), (2, 0, 0, 2, 1): (None, 2), (1, 0, 0, 1, 2): (0, 1), (1, 0, 0, 2, 2): (0, 1)}, [(0,0,1),(0,1,1),(0,2,1)]),
 'c112': ({(1, 0, 0, 0, 1): (None, 1), (1, 0, 1, 0, 2): (None, 2), (2, 0, 0, 0, 1): (0, 2), (1, 0, 0, 0, 2): (2, 1), (2, 0, 0, 0, 0): (None, 2), (2, 0, 1, 0, 2): (1, 1), (2, 0, 0, 0, 2): (3, 2), (1, 0, 0, 1, 2): (1, 1), (1, 0, 0, 0, 0): (None, 1)}, [(0,0,1),(0,1,1),(0,2,2)]),
 'c121': ({(1, 0, 0, 0, 2): (0, 1), (2, 0, 1, 0, 1): (0, 2), (1, 0, 0, 0, 0): (None, 2), (2, 0, 0, 0, 1): (2, 2), (2, 0, 0, 0, 0): (None, 2), (2, 0, 0, 0, 2): (None, 1), (2, 0, 1, 0, 2): (0, 1), (1, 0, 0, 0, 1): (1, 1), (1, 0, 0, 2, 2): (0, 1), (2, 0, 0, 2, 1): (3, 2), (1, 0, 0, 2, 1): (2, 1)}, [(0,0,1),(0,1,2),(0,2,1)]),
}
def run(name, frames, Cs):
    rules, init = ALG[name]
    M.A2[:] = parse(rules)
    M.RULE_FRAMES[:] = [0, 1, 2, 3]
    start = tuple(((x, y), c - 1) for x, y, c in init)
    res = []
    for C in Cs:
        row = []
        for R in Cs:
            row.append(check(C, R, frames, start))
        res.append((C, row))
    return res
def check(C, R, frames, start):
    pats = {}
    seen = {start}; stack = [start]; edges = {}
    while stack:
        c = stack.pop()
        out, err = M.succs(c, C, R, frames, pats)
        if err: return err
        edges[c] = out
        for d in out:
            if d not in seen: seen.add(d); stack.append(d)
    for v in itertools.product(range(C), range(R)):
        sub = set(c for c in seen if all(q != v for q, _ in c))
        state = {}
        for u in sub:
            if u in state: continue
            stk = [(u, iter([d for d in edges[u] if d in sub]))]; state[u] = 1
            while stk:
                x, it = stk[-1]; nxt = next(it, None)
                if nxt is None: state[x] = 2; stk.pop(); continue
                if state.get(nxt) == 1: return 'miss'
                if nxt not in state:
                    state[nxt] = 1; stk.append((nxt, iter([d for d in edges[nxt] if d in sub])))
    return 'ok%d' % len(seen)
if __name__ == '__main__':
    for name in ALG:
        for C, row in run(name, [0,1,2,3], range(7, 13)):
            print(name, C, row)
