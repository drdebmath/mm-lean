"""Variant: the scheduler sends all robots of a node with an `either` rule the same way."""
import itertools, sys
import search
def succs_u(n, conf, rules):
    terminal = True; per_node = []
    for x in range(n):
        o = conf[x]
        if o == 0: continue
        v = (conf[(x - 1) % n], o, conf[(x + 1) % n])
        a = search.get(rules, v)
        if a is None: raise search.Need(search.canon(v))
        if a != 'N': terminal = False
        if a in 'NS': per_node.append([((x, o),)])
        elif a == 'L': per_node.append([(((x - 1) % n, o),)])
        elif a == 'R': per_node.append([(((x + 1) % n, o),)])
        else: per_node.append([(((x + 1) % n, o),), (((x - 1) % n, o),)])
    if terminal: return None
    res = set()
    for combo in itertools.product(*per_node):
        c = [0] * n
        for part in combo:
            for (y, m) in part: c[y] += m
        res.add(tuple(c))
    return sorted(res)
search.succs = succs_u
import search2, search4
search2.succs = succs_u; search4.succs = succs_u
if __name__ == '__main__':
    k = int(sys.argv[1]); n = int(sys.argv[2]); L = 0
    for st in search.starts(n, k):
        best = search4.make(n, st); c, v = best(()); L += c
        print(n, ''.join(map(str, st)), 'leaves', c, flush=True)
    print('k', k, 'n', n, 'leaves', L)
