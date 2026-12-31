/* C version of confine2.py (pair mode): confinement of two robots that see no third robot.
   Quarter plane (walls: row 0 and column 0). Homes hA in [0, rho+2]^2, hB with |hB-hA|_1 <= M, hB inside.
   Adversary must keep each robot within Manhattan rho of its home forever.  Prints the lost instances
   (count, and the largest home distance |hA-hB| among them, and whether any lost instance is far from walls).
   usage: ./confine2 rho M [AMAX]  (hA in [0,AMAX]^2; AMAX >= M + rho + 2 covers every pair up to symmetry)          build: cc -O2 -o confine2 confine2.c */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int rho, M, AMAX;
static const int DR[4] = {-1, 0, 1, 0}, DC[4] = {0, 1, 0, -1};
static const int G[8][2][2] = {{{1,0},{0,1}},{{0,-1},{1,0}},{{-1,0},{0,-1}},{{0,1},{-1,0}},
                               {{1,0},{0,-1}},{{-1,0},{0,1}},{{0,1},{1,0}},{{0,-1},{-1,0}}};
static int GACT[8][4];
static int dirOf(int r, int c) { for (int d = 0; d < 4; d++) if (DR[d] == r && DC[d] == c) return d; return -1; }
static int W;          /* box side: positions relative to home in [-rho, rho] */
static int hr[2], hc[2];
static int inball(int i, int r, int c) { return r >= 0 && c >= 0 && abs(r - hr[i]) + abs(c - hc[i]) <= rho; }
static int enc(int i, int r, int c) { return (r - hr[i] + rho) * W + (c - hc[i] + rho); }
static unsigned char *lose;
static long idx(int pa, int pb, int t) { return ((long)pa * W * W + pb) * 2 + t; }

static int solve(void) {
    long N = (long)W * W * W * W * 2;
    memset(lose, 0, N);
    int changed = 1;
    while (changed) {
        changed = 0;
        for (int pa = 0; pa < W * W; pa++) {
            int ar = pa / W - rho + hr[0], ac = pa % W - rho + hc[0];
            if (!inball(0, ar, ac)) continue;
            for (int pb = 0; pb < W * W; pb++) {
                int br = pb / W - rho + hr[1], bc = pb % W - rho + hc[1];
                if (!inball(1, br, bc)) continue;
                for (int t = 0; t < 2; t++) {
                    long s = idx(pa, pb, t); if (lose[s]) continue;
                    int r[2] = {ar, br}, c[2] = {ac, bc}, o = 1 - t;
                    int cont[4];
                    for (int d = 0; d < 4; d++) {
                        int qr = r[t] + DR[d], qc = c[t] + DC[d];
                        if (qr < 0 || qc < 0) cont[d] = -1; else cont[d] = (r[o] == qr && c[o] == qc) ? 1 : 0;
                    }
                    int stab[8], ns = 0;
                    for (int g = 0; g < 8; g++) { int ok = 1; for (int d = 0; d < 4; d++) if (cont[GACT[g][d]] != cont[d]) { ok = 0; break; } if (ok) stab[ns++] = g; }
                    /* stay */
                    int win = lose[idx(pa, pb, 1 - t)];
                    for (int d = 0; d < 4 && !win; d++) {
                        if (cont[d] == -1) continue;
                        int all = 1, seen[4] = {0, 0, 0, 0};
                        for (int k = 0; k < ns && all; k++) {
                            int w = GACT[stab[k]][d]; if (seen[w]) continue; seen[w] = 1;
                            int nr = r[t] + DR[w], nc = c[t] + DC[w];
                            if (!inball(t, nr, nc)) continue;      /* escape: controller wins this outcome */
                            int npa = pa, npb = pb;
                            if (t == 0) npa = enc(0, nr, nc); else npb = enc(1, nr, nc);
                            if (!lose[idx(npa, npb, 1 - t)]) all = 0;
                        }
                        if (all) win = 1;
                    }
                    if (win) { lose[s] = 1; changed = 1; }
                }
            }
        }
    }
    return lose[idx(enc(0, hr[0], hc[0]), enc(1, hr[1], hc[1]), 0)] || lose[idx(enc(0, hr[0], hc[0]), enc(1, hr[1], hc[1]), 1)];
}
int main(int argc, char **argv) {
    rho = atoi(argv[1]); M = atoi(argv[2]); AMAX = argc > 3 ? atoi(argv[3]) : rho + 2; W = 2 * rho + 1;
    for (int g = 0; g < 8; g++) for (int d = 0; d < 4; d++) GACT[g][d] = dirOf(G[g][0][0] * DR[d] + G[g][0][1] * DC[d], G[g][1][0] * DR[d] + G[g][1][1] * DC[d]);
    lose = malloc((long)W * W * W * W * 2);
    long n = 0, bad = 0; int maxd = -1, farbad = 0;
    for (int a1 = 0; a1 <= AMAX; a1++) for (int a2 = 0; a2 <= AMAX; a2++)
        for (int d1 = -M; d1 <= M; d1++) for (int d2 = -M; d2 <= M; d2++) {
            if (abs(d1) + abs(d2) > M) continue;
            if (a1 + d1 < 0 || a2 + d2 < 0) continue;
            hr[0] = a1; hc[0] = a2; hr[1] = a1 + d1; hc[1] = a2 + d2; n++;
            if (solve()) {
                bad++; if (abs(d1) + abs(d2) > maxd) maxd = abs(d1) + abs(d2);
                if (bad <= 5) printf("lost: homes (%d,%d) (%d,%d)\n", a1, a2, a1 + d1, a2 + d2);
            }
        }
    printf("rho %d M %d instances %ld lost %ld (max home distance among lost: %d)\n", rho, M, n, bad, maxd);
    return 0;
}
