import chiral2 as Ch, a2phi2 as M, sys
name = sys.argv[1]; C = int(sys.argv[2]); R = int(sys.argv[3]); steps = int(sys.argv[4])
rules, init = Ch.ALG[name]
M.A2[:] = Ch.parse(rules); M.RULE_FRAMES[:] = [0,1,2,3]
conf = tuple(((x, y), c - 1) for x, y, c in init)
for t in range(steps):
    out, err = M.succs(conf, C, R, [0,1,2,3], {})
    print(t, sorted(conf), 'branches', len(out) if out else err)
    conf = out[-1] if len(sys.argv) > 5 else out[0]
