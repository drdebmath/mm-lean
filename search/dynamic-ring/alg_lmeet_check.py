"""Exhaustive check: in an LW window, at every meeting at the landmark during the second half in which
both flags (blocked in the last round of the first half) are set, the nodes visited by the two agents
during the second half cover the ring. Node meetings elsewhere cost one stay round; catches end the run.
Also reports how often flags (1,1), (1,0), (0,0) occur at landmark meetings in the second half."""
import sys

def run(n, W):
    full = (1 << n) - 1
    stats = {"11": 0, "10": 0, "00": 0, "viol": 0}
    seen = set()
    stack = []
    for pa in range(n):
        for pb in range(n):
            if pa == pb: continue
            for da in (1, -1):
                for db in (1, -1):
                    stack.append((0, pa, da, pa == 0, pb, db, pb == 0, False, False, False, None, None, 0, 0))
    while stack:
        st = stack.pop()
        if st in seen: continue
        seen.add(st)
        t, pa, da, sa, pb, db, sb, bla, blb, stay, fa, fb, ma, mb = st
        if t == W:
            fa = (not sa) and bla
            fb = (not sb) and blb
            if fa: da = -da
            if fb: db = -db
            ma, mb = 1 << pa, 1 << pb
        if t == 2 * W:
            continue
        if stay:
            stack.append((t + 1, pa, da, sa, pb, db, sb, False, False, False, fa, fb, ma, mb))
            continue
        ea = None if sa else (pa if da == 1 else (pa - 1) % n)
        eb = None if sb else (pb if db == 1 else (pb - 1) % n)
        for r in {None, ea, eb}:
            mva = (ea is not None) and ea != r
            mvb = (eb is not None) and eb != r
            npa = (pa + da) % n if mva else pa
            npb = (pb + db) % n if mvb else pb
            nma = (ma | (1 << npa)) if t >= W else 0
            nmb = (mb | (1 << npb)) if t >= W else 0
            nstay = False
            if npa == npb:
                if npa == 0:
                    if t + 1 > W:
                        key = ("1" if fa else "0") + ("1" if fb else "0")
                        key = "10" if key == "01" else key
                        stats[key] += 1
                        if key == "11" and (nma | nmb) != full:
                            stats["viol"] += 1
                    continue
                if mva and mvb: nstay = True
                else: continue
            stack.append((t + 1, npa, da, sa or npa == 0, npb, db, sb or npb == 0,
                          (not sa) and not mva, (not sb) and not mvb, nstay, fa, fb, nma, nmb))
    return stats, len(seen)

for n in range(3, int(sys.argv[1]) + 1):
    for W in sorted({max(1, n - 2), 2 * n, 3 * n}):
        s, k = run(n, W)
        print(n, W, s, k)
