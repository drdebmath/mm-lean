import sys, mc, explore as X, rules
X.K = 7; K = 7
def twin_options(g):
    a = rules.axis_robot(g)
    opts = []
    # mirror of robot r about axis robot a: r' = 2a - r ; direction reversed
    for r in range(K):
        if r == a: continue
        rp = (2 * a - r) % K
        if r > rp: continue
        for d in (1, -1):
            E = [(r, d), (rp, -d)]
            ok = all(mc_ok for mc_ok in [X.apply(g, [m]) is not None for m in E]) and X.apply(g, E) is not None
            if ok: opts.append(E)
    return opts
if __name__ == "__main__":
  for n, cfg in [(10, (1,0,1,0,1,0,0)), (13, (2,0,2,0,2,0,0))]:
      g = X.canon(cfg)
      for E in twin_options(g):
          R = lambda h, E=E, g=g: E if h == g else rules.rule_star(h)
          ns, bad, cyc = mc.check(R, 7, n)
          print(n, E, len(bad), cyc[:1])
