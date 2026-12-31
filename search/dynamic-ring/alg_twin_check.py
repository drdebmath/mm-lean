"""Check the twin-meeting certificate of the landmark window (LW) by exhaustive search.

Twin meeting: both agents step onto the landmark (node 0) in the same round, neither having stopped before.
Claims checked for every start and every adversary:
 (i)  at a twin meeting in the second half, the flags 'blocked in the last round of the first half' are equal;
 (ii) if both flags are set, the nodes visited by the two agents during the second half cover the ring.
"""
import sys

def run(n, W):
    full = (1 << n) - 1
    viol_i = viol_ii = twins_cert = twins_uncert = twins_in_A = 0
    seen = set()
    stack = []
    for pa in range(1, n):
        for pb in range(1, n):
            if pa == pb: continue
            for da in (1, -1):
                for db in (1, -1):
                    stack.append((0, pa, da, pb, db, False, False, None, None, 0, 0))
    while stack:
        st = stack.pop()
        if st in seen: continue
        seen.add(st)
        t, pa, da, pb, db, bla, blb, fa, fb, ma, mb = st
        if t == W:
            fa, fb = bla, blb
            if bla: da = -da
            if blb: db = -db
            ma, mb = 1 << pa, 1 << pb
        if t == 2 * W:
            continue
        ea = pa if da == 1 else (pa - 1) % n
        eb = pb if db == 1 else (pb - 1) % n
        for r in {None, ea, eb}:
            mva, mvb = ea != r, eb != r
            npa = (pa + da) % n if mva else pa
            npb = (pb + db) % n if mvb else pb
            nma = ma | (1 << npa) if t >= W else 0
            nmb = mb | (1 << npb) if t >= W else 0
            if npa == 0 and npb == 0:              # twin meeting at the landmark
                if t + 1 <= W:
                    twins_in_A += 1
                else:
                    if fa != fb: viol_i += 1
                    if fa and fb:
                        twins_cert += 1
                        if (nma | nmb) != full: viol_ii += 1
                    else:
                        twins_uncert += 1
                continue
            if npa == npb or npa == 0 or npb == 0:  # other co-location, or one agent stops: not a twin
                continue
            stack.append((t + 1, npa, da, npb, db, not mva, not mvb, fa, fb, nma, nmb))
    return viol_i, viol_ii, twins_cert, twins_uncert, twins_in_A, len(seen)

for n in range(3, int(sys.argv[1]) + 1):
    print(n, run(n, 2 * n))
