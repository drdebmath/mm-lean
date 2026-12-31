"""Worst CTA survival time for the paper's schedule over ID pairs (r, Delta, 0), r <= rmax."""
import math, sys, time
import lb_cta

def run(n, rmax):
    R = n // 16
    Delta = R + 1
    t0 = 2 * R + 2
    g0 = n // 2 + 1 if (n // 2) % 2 == 0 else n // 2
    ids = [lb_cta.interleave(r, Delta, 0) for r in range(1, rmax + 1)]
    T = 80 * n * n.bit_length()
    worst = (0, None)
    for i, I in enumerate(ids):
        for j, J in enumerate(ids):
            if i == j:
                continue
            res = lb_cta.cta_run(n, lambda t, I=I: lb_cta.paper_direction(I, t0 + t + 1),
                                 lambda t, J=J: lb_cta.paper_direction(J, t0 + t + 1), g0, T, check=False)
            both = max(x if x is not None else T for x in (res["loopA"], res["loopB"]))
            if both > worst[0]:
                worst = (both, (i + 1, j + 1))
    return worst

if __name__ == "__main__":
    for n in [int(a) for a in sys.argv[1:]]:
        t = time.time()
        w, p = run(n, 6)
        print(f"n={n} worst_both={w} /n={w/n:.1f} /(n log2 n)={w/(n*math.log2(n)):.2f} pair={p} "
              f"({time.time()-t:.0f}s)", flush=True)
