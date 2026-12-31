"""The student's family (DirectedDFS.lean docstring) and runs of sim.py on it."""
import sys
from sim import Sim, check_dispersed


def family(t, m=None):
    m = t if m is None else m
    # node ids: p1..pm -> 0..m-1 ; a_j, b_j for j = 2..t ; e
    P = list(range(m))
    a = {j: m + 2 * (j - 2) for j in range(2, t + 1)}
    b = {j: m + 2 * (j - 2) + 1 for j in range(2, t + 1)}
    e = m + 2 * (t - 1)
    n = e + 1
    out = [None] * n
    for i in range(m):
        nxt = P[i + 1] if i < m - 1 else a[2]
        out[P[i]] = [nxt, P[0]]
    for j in range(2, t + 1):
        out[a[j]] = [b[j]]
        out[b[j]] = [P[0], a[j + 1] if j < t else e]
    out[e] = [P[0]]
    start = {P[0]: list(range(1, m + 2))}
    nid = m + 2
    for j in range(2, t + 1):
        start[a[j]] = [nid, nid + 1]
        nid += 2
    return out, start


if __name__ == "__main__":
    for mode in [("order", "erase", "smaller"), ("depth", "erase", "smaller"),
                 ("order", "erase", "always"), ("order", "adopt", "smaller")]:
        print("mode rank=%s merge=%s root_update=%s" % mode)
        for t in range(2, 9):
            out, start = family(t)
            k = sum(len(r) for r in start.values()); n = len(out)
            sim = Sim(out, start, rank_mode=mode[0], merge=mode[1], root_update=mode[2])
            try:
                T = sim.run()
                ok = check_dispersed(sim)
                print(f"  t={t} n={n} k={k} rounds={T} dispersed={ok} k^2*Dout={k*k*2} "
                      f"1.5t^2(t-1)={1.5*t*t*(t-1):.0f} k^3/18={k**3/18:.0f} "
                      f"ratio rounds/k^2={T/(k*k):.2f} approx={sim.approx_walks} odd={sim.odd_events}")
            except RuntimeError as ex:
                print(f"  t={t}: FAILED: {ex}")
