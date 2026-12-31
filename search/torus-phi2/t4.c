/* t4.c -- lazy exhaustive synthesis of perpetual torus exploration algorithms
 * for NR (default 4) OBLIVIOUS robots with visibility phi = 2, FSYNC.
 * Adapted from search/torus/tsearch.c (3 robots, phi = 1, colours).
 *
 * Model (Darwich et al., TCS 2023, Section 3):
 *   view = occupancy of the 12 nodes at graph distance 1..2 from the robot
 *   (4 neighbours, 4 nodes at distance 2 in a straight line, 4 diagonal nodes).
 *   Opaque robots: the straight node at distance 2 in direction d is hidden
 *   when the neighbour in direction d is occupied (encoded as empty; the robot
 *   knows it is hidden since it sees the neighbour).  Diagonal nodes are never
 *   hidden (no node lies strictly between them and the robot on a line).
 *   Each round the adversary applies an arbitrary element of D4 (C4 with
 *   -chiral) to each robot's view independently (self-inconsistent robots).
 *   WLOG the rule table is D4-equivariant: defined on orbit representatives;
 *   the adversary picks the global move among the images of the
 *   representative's move under the stabiliser of the view.
 *   Two robots on one node is fatal; unless -swap, a swap along an edge is
 *   fatal too (exclusive algorithms).
 *   Perpetual exploration from init I: for every node v, the reachable state
 *   graph restricted to states not occupying v is acyclic.
 *
 * Search: DFS over rule tables, a rule fixed only when a reachable state needs
 * it.  Pruning: possible collision; a newly closed cycle that misses a node;
 * a cap on the number of reachable states (cap hits reported: 0 = exhaustive).
 *
 * Usage: t4 [-n NR] [-chiral] [-swap] [-cap N] [-sols K] [-idle0] [-move0]
 *           [-preset F] [-fixed] [-rev] -t C R [-t C R ...]
 *   stdin: one initial shape per line, "x1 y1 x2 y2 ... " (NR points);
 *   the shape is placed on every torus (joint search).
 *   -idle0 / -move0 : force the rule of the empty view to Idle / Move.
 * Directions: 0=E 1=N 2=W 3=S.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

#define MAXT 16
#define MAXN 2048
#define MAXR 5
#define NVIEW 4096

static int NR = 4, CHIRAL = 0, SWAP_OK = 0, CAP = 20000, MAXSOLS = 1, FIXED = 0, REV = 0;
static int FORCE0 = -1, LOOSE = 0; /* -1 free, 0 idle, 1 move */

/* ---------- views ---------- */
/* slot s: 0..3 neighbour in dir d, 4..7 straight distance 2 in dir d, 8..11 diagonal k (angle 45+90k) */
static const int DX[4] = {1, 0, -1, 0}, DY[4] = {0, 1, 0, -1};
static int slotx[12], sloty[12];
static int NG, Gk[8], Gr[8];
static int gapp(int g, int d) { return Gr[g] ? ((Gk[g] - d) % 4 + 4) % 4 : (d + Gk[g]) % 4; }
static int gdiag(int g, int k) { return Gr[g] ? (((Gk[g] - k - 1) % 4) + 4) % 4 : (k + Gk[g]) % 4; }
static int ginv(int g, int d) { for (int e = 0; e < 4; e++) if (gapp(g, e) == d) return e; return -1; }
static int gslot(int g, int s) {
    if (s < 4) return gapp(g, s);
    if (s < 8) return 4 + gapp(g, s - 4);
    return 8 + gdiag(g, s - 8);
}
static int tview(int g, int v) { int w = 0; for (int s = 0; s < 12; s++) if (v >> s & 1) w |= 1 << gslot(g, s); return w; }
static int valid_view(int v) {
    if (__builtin_popcount(v) > NR - 1) return 0;
    for (int d = 0; d < 4; d++) if ((v >> d & 1) && (v >> (4 + d) & 1)) return 0; /* hidden must be 0 */
    return 1;
}
#define MAXREP 1024
static int canonv[NVIEW], ngs[NVIEW], gsl[NVIEW][8];
static int nrep, repv[MAXREP], nact[MAXREP], actm[MAXREP][5];
static int nopt[NVIEW][5], optm[NVIEW][5][4];
static int preset[MAXREP];

static void init_views(void) {
    for (int d = 0; d < 4; d++) { slotx[d] = DX[d]; sloty[d] = DY[d]; slotx[4 + d] = 2 * DX[d]; sloty[4 + d] = 2 * DY[d]; }
    int dgx[4] = {1, -1, -1, 1}, dgy[4] = {1, 1, -1, -1};
    for (int k = 0; k < 4; k++) { slotx[8 + k] = dgx[k]; sloty[8 + k] = dgy[k]; }
    NG = 0;
    for (int r = 0; r < (CHIRAL ? 1 : 2); r++) for (int k = 0; k < 4; k++) { Gk[NG] = k; Gr[NG] = r; NG++; }
    /* sanity: gslot is a geometric map */
    for (int g = 0; g < NG; g++) for (int s = 0; s < 12; s++) {
        int x = slotx[s], y = sloty[s], X, Y, t = gslot(g, s);
        /* rotation by Gk*90 after optional reflection y->-y */
        if (Gr[g]) y = -y;
        X = x; Y = y;
        for (int i = 0; i < Gk[g]; i++) { int z = X; X = -Y; Y = z; }
        if (X != slotx[t] || Y != sloty[t]) { fprintf(stderr, "slot map bug g=%d s=%d\n", g, s); exit(1); }
    }
    int repof[NVIEW];
    for (int x = 0; x < NVIEW; x++) repof[x] = -1;
    nrep = 0;
    for (int x = 0; x < NVIEW; x++) {
        if (!valid_view(x)) { canonv[x] = -1; continue; }
        int best = 1 << 30;
        for (int g = 0; g < NG; g++) { int y = tview(g, x); if (y < best) best = y; }
        if (repof[best] < 0) { repof[best] = nrep; repv[nrep++] = best; }
        canonv[x] = repof[best];
        ngs[x] = 0;
        for (int g = 0; g < NG; g++) if (tview(g, x) == best) gsl[x][ngs[x]++] = g;
    }
    for (int i = 0; i < nrep; i++) {
        int v = repv[i], seen[4] = {0, 0, 0, 0};
        nact[i] = 0; actm[i][nact[i]++] = 4;
        for (int d = 0; d < 4; d++) {
            if (seen[d]) continue;
            for (int j = 0; j < ngs[v]; j++) seen[gapp(gsl[v][j], d)] = 1;
            actm[i][nact[i]++] = d;
        }
    }
    for (int x = 0; x < NVIEW; x++) {
        if (canonv[x] < 0) continue;
        int i = canonv[x];
        for (int a = 0; a < nact[i]; a++) {
            int m = actm[i][a], n = 0, got[5] = {0};
            if (m == 4) { optm[x][a][0] = 4; n = 1; }
            else for (int j = 0; j < ngs[x]; j++) {
                int gm = ginv(gsl[x][j], m);
                if (!got[gm]) { got[gm] = 1; optm[x][a][n++] = gm; }
            }
            nopt[x][a] = n;
        }
    }
}

/* ---------- tori ---------- */
static int NT, TC[MAXT], TR[MAXT], TN[MAXT];
static int *nbr[MAXT];      /* nbr[t][p*4+d] */
static int *slotn[MAXT];    /* slotn[t][p*12+s] */
static unsigned char *occ[MAXT];

typedef struct { uint8_t t; uint16_t r[MAXR]; } St;
static uint64_t skey(const St *s) {
    uint64_t k = s->t;
    for (int i = 0; i < NR; i++) k = (k << 11) | s->r[i];
    return k;
}

static int rules[MAXREP];
static St *states; static int nseen;
static uint64_t *hkeys; static int *hval; static int HSZ;
static int *expd, *nsucc, *pool, poolp, POOLSZ, *exptrail, nexptrail;
static long long nodes, caphits, nsols;

static int hfind(uint64_t k) {
    uint64_t h = (k * 0x9E3779B97F4A7C15ULL) >> 20; int i = (int)(h & (HSZ - 1));
    while (hval[i] >= 0) { if (hkeys[i] == k) return hval[i]; i = (i + 1) & (HSZ - 1); }
    return -1;
}
static void hins(uint64_t k, int v) {
    uint64_t h = (k * 0x9E3779B97F4A7C15ULL) >> 20; int i = (int)(h & (HSZ - 1));
    while (hval[i] >= 0) i = (i + 1) & (HSZ - 1);
    hkeys[i] = k; hval[i] = v;
}
static void hdel(uint64_t k) {
    uint64_t h = (k * 0x9E3779B97F4A7C15ULL) >> 20; int i = (int)(h & (HSZ - 1));
    while (hkeys[i] != k || hval[i] < 0) i = (i + 1) & (HSZ - 1);
    hval[i] = -1;
    /* re-insert the rest of the cluster to keep linear probing correct */
    int j = (i + 1) & (HSZ - 1);
    while (hval[j] >= 0) { uint64_t kk = hkeys[j]; int vv = hval[j]; hval[j] = -1; hins(kk, vv); j = (j + 1) & (HSZ - 1); }
}
static int add_state(const St *s) { int id = nseen++; states[id] = *s; hins(skey(s), id); expd[id] = -1; return id; }
static void undo(int mseen, int mexp, int mpool) {
    while (nexptrail > mexp) { int l = exptrail[--nexptrail]; expd[l] = -1; }
    while (nseen > mseen) { nseen--; hdel(skey(&states[nseen])); }
    poolp = mpool;
}
static void sortr(uint16_t *r) {
    for (int a = 1; a < NR; a++) { uint16_t x = r[a]; int b = a - 1; while (b >= 0 && r[b] > x) { r[b + 1] = r[b]; b--; } r[b + 1] = x; }
}

static int view_of(int t, int p) {
    int v = 0;
    for (int s = 0; s < 12; s++) if (occ[t][slotn[t][p * 12 + s]]) v |= 1 << s;
    for (int d = 0; d < 4; d++) if (v >> d & 1) v &= ~(1 << (4 + d));
    return v;
}

#define MAXSUCC 1024
static St sbuf[MAXSUCC];
/* returns number of successors, -1 collision, -2-rep undefined rule */
static int successors(const St *s) {
    int t = s->t, pos[MAXR], vw[MAXR];
    for (int i = 0; i < NR; i++) { pos[i] = s->r[i]; occ[t][pos[i]] = 1; }
    for (int i = 0; i < NR; i++) vw[i] = view_of(t, pos[i]);
    for (int i = 0; i < NR; i++) occ[t][pos[i]] = 0;
    int no[MAXR], om[MAXR][4];
    for (int i = 0; i < NR; i++) {
        int rp = canonv[vw[i]];
        if (rp < 0) { fprintf(stderr, "invalid view\n"); exit(3); }
        if (rules[rp] < 0) return -2 - rp;
        int a = rules[rp];
        no[i] = nopt[vw[i]][a];
        for (int k = 0; k < no[i]; k++) om[i][k] = optm[vw[i]][a][k];
    }
    int n = 0, ch[MAXR] = {0};
    for (;;) {
        int dst[MAXR];
        for (int i = 0; i < NR; i++) { int m = om[i][ch[i]]; dst[i] = (m == 4) ? pos[i] : nbr[t][pos[i] * 4 + m]; }
        for (int i = 0; i < NR; i++) for (int j = i + 1; j < NR; j++) {
            if (dst[i] == dst[j]) return -1;
            if (!SWAP_OK && dst[i] == pos[j] && dst[j] == pos[i]) return -1;
        }
        St ns; ns.t = (uint8_t)t;
        for (int i = 0; i < NR; i++) ns.r[i] = (uint16_t)dst[i];
        sortr(ns.r);
        uint64_t k = skey(&ns); int dup = 0;
        for (int q = 0; q < n; q++) if (skey(&sbuf[q]) == k) { dup = 1; break; }
        if (!dup) { if (n >= MAXSUCC) { fprintf(stderr, "succ overflow\n"); exit(2); } sbuf[n++] = ns; }
        int i = 0;
        while (i < NR && ++ch[i] == no[i]) { ch[i] = 0; i++; }
        if (i == NR) break;
    }
    return n;
}

static int *mark, *prv, *bq; static int gen = 1;
static int bad_cycle(int s, int t) {
    gen++;
    int qh = 0, qt = 0, found = (s == t);
    mark[t] = gen; prv[t] = -1; bq[qt++] = t;
    while (qh < qt && !found) {
        int u = bq[qh++];
        if (expd[u] < 0) continue;
        for (int k = 0; k < nsucc[u]; k++) {
            int w = pool[expd[u] + k];
            if (mark[w] != gen) { mark[w] = gen; prv[w] = u; if (w == s) { found = 1; break; } bq[qt++] = w; }
        }
    }
    if (!found) return 0;
    int tor = states[s].t, N = TN[tor];
    static char cov[MAXN]; memset(cov, 0, N); int nc = 0;
    int u = s;
    for (;;) {
        for (int i = 0; i < NR; i++) { int p = states[u].r[i]; if (!cov[p]) { cov[p] = 1; nc++; } }
        if (u == t) break;
        u = prv[u];
        if (u < 0) break;
    }
    return nc < N;
}

static int *indeg, *kq;
static int final_ok(void) {
    for (int tor = 0; tor < NT; tor++)
        for (int v = 0; v < TN[tor]; v++) {
            int cnt = 0, tot = 0, qt = 0;
            for (int l = 0; l < nseen; l++) {
                indeg[l] = -1;
                if (states[l].t != tor) continue;
                int in = 1; for (int i = 0; i < NR; i++) if (states[l].r[i] == v) in = 0;
                if (in) { indeg[l] = 0; tot++; }
            }
            for (int l = 0; l < nseen; l++) if (indeg[l] >= 0)
                for (int k = 0; k < nsucc[l]; k++) { int w = pool[expd[l] + k]; if (indeg[w] >= 0) indeg[w]++; }
            for (int l = 0; l < nseen; l++) if (indeg[l] == 0) kq[qt++] = l;
            while (qt) {
                int u = kq[--qt]; cnt++;
                for (int k = 0; k < nsucc[u]; k++) { int w = pool[expd[u] + k]; if (indeg[w] > 0 && --indeg[w] == 0) kq[qt++] = w; }
            }
            if (cnt < tot) return 0;
        }
    return 1;
}

static void print_rules(FILE *f) {
    /* one rule per line: 12-bit view (slot list) -> move (global dir of rep) */
    for (int i = 0; i < nrep; i++) if (rules[i] >= 0) {
        fprintf(f, "RULE %d", repv[i]);
        fprintf(f, " [");
        for (int s = 0; s < 12; s++) if (repv[i] >> s & 1) fprintf(f, " (%d,%d)", slotx[s], sloty[s]);
        fprintf(f, " ] -> %s\n", (const char *[]){"E", "N", "W", "S", "Idle"}[actm[i][rules[i]]]);
    }
}

static int solve(int *wl, int nwl) {
    nodes++;
    if ((nodes & ((1 << 22) - 1)) == 0) { fprintf(stderr, "  ..nodes %lld seen %d\n", nodes, nseen); }
    while (nwl > 0) {
        int s = wl[--nwl];
        if (expd[s] >= 0) continue;
        int n = successors(&states[s]);
        if (n == -1) return 0;
        if (n <= -2) {
            if (FIXED) return 0;
            int rp = -2 - n;
            int *cw = malloc(sizeof(int) * (nwl + 1 + CAP + 16));
            for (int aa = 0; aa < nact[rp]; aa++) {
                int a = REV ? nact[rp] - 1 - aa : aa;
                if (preset[rp] >= 0 && a != preset[rp]) continue;
                int ms = nseen, me = nexptrail, mp = poolp;
                memcpy(cw, wl, sizeof(int) * nwl); cw[nwl] = s;
                rules[rp] = a;
                int stop = solve(cw, nwl + 1);
                rules[rp] = -1;
                undo(ms, me, mp);
                if (stop) { free(cw); return 1; }
            }
            free(cw);
            return 0;
        }
        if (poolp + n > POOLSZ) { fprintf(stderr, "pool overflow\n"); exit(2); }
        expd[s] = poolp; nsucc[s] = n; exptrail[nexptrail++] = s;
        int base = poolp; poolp += n;
        St loc[MAXSUCC]; memcpy(loc, sbuf, sizeof(St) * n);
        for (int k = 0; k < n; k++) {
            int id = hfind(skey(&loc[k]));
            if (id < 0) {
                if (nseen >= CAP) { caphits++; return 0; }
                id = add_state(&loc[k]);
                wl[nwl++] = id;
            }
            pool[base + k] = id;
        }
        for (int k = 0; k < n; k++) {
            int id = pool[base + k];
            if (expd[id] >= 0 || id == s) { if (bad_cycle(s, id)) return 0; }
        }
    }
    if (!final_ok()) return 0;
    nsols++;
    printf("SOL\n"); print_rules(stdout); printf("ENDSOL\n"); fflush(stdout);
    return nsols >= MAXSOLS;
}

int main(int argc, char **argv) {
    const char *presetfn = NULL;
    NT = 0;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "-n")) NR = atoi(argv[++i]);
        else if (!strcmp(argv[i], "-chiral")) CHIRAL = 1;
        else if (!strcmp(argv[i], "-swap")) SWAP_OK = 1;
        else if (!strcmp(argv[i], "-cap")) CAP = atoi(argv[++i]);
        else if (!strcmp(argv[i], "-sols")) MAXSOLS = atoi(argv[++i]);
        else if (!strcmp(argv[i], "-idle0")) FORCE0 = 0;
        else if (!strcmp(argv[i], "-move0")) FORCE0 = 1;
        else if (!strcmp(argv[i], "-fixed")) FIXED = 1;
        else if (!strcmp(argv[i], "-rev")) REV = 1;
        else if (!strcmp(argv[i], "-loose")) LOOSE = 1;
        else if (!strcmp(argv[i], "-preset")) presetfn = argv[++i];
        else if (!strcmp(argv[i], "-t")) { TC[NT] = atoi(argv[++i]); TR[NT] = atoi(argv[++i]); NT++; }
        else { fprintf(stderr, "bad arg %s\n", argv[i]); return 1; }
    }
    if (NT == 0 || NR > MAXR || NR < 2) { fprintf(stderr, "need -t C R, 2<=n<=5\n"); return 1; }
    init_views();
    for (int i = 0; i < nrep; i++) preset[i] = -1;
    if (FORCE0 >= 0) preset[canonv[0]] = FORCE0 == 0 ? 0 : 1;
    if (presetfn) {
        /* preset file: lines "viewbits move" with view in GLOBAL orientation, move E/N/W/S/I */
        FILE *f = fopen(presetfn, "r"); char line[256];
        if (!f) { perror(presetfn); return 1; }
        while (fgets(line, sizeof line, f)) {
            int v; char m;
            if (line[0] == '#' || sscanf(line, "%d %c", &v, &m) != 2) continue;
            int rp = canonv[v], g = gsl[v][0];
            int gm = (m == 'I') ? 4 : (m == 'E' ? 0 : m == 'N' ? 1 : m == 'W' ? 2 : 3);
            int lm = gm == 4 ? 4 : gapp(g, gm), found = -1;
            for (int a = 0; a < nact[rp]; a++) {
                int am = actm[rp][a];
                if (am == 4 || lm == 4) { if (am == lm) found = a; continue; }
                for (int j = 0; j < ngs[repv[rp]]; j++) if (gapp(gsl[repv[rp]][j], am) == lm) found = a;
            }
            if (found < 0) { fprintf(stderr, "preset: no action for %d %c\n", v, m); return 1; }
            if (!LOOSE && nopt[v][found] != 1) { printf("# PRESET AMBIGUOUS %d %c\n", v, m); return 0; }
            if (nopt[v][found] == 1 && optm[v][found][0] != gm) { printf("# PRESET AMBIGUOUS %d %c\n", v, m); return 0; }
            if (preset[rp] >= 0 && preset[rp] != found) { printf("# PRESET CONFLICT %d %c\n", v, m); return 0; }
            preset[rp] = found;
        }
        fclose(f);
    }
    for (int t = 0; t < NT; t++) {
        TN[t] = TC[t] * TR[t];
        if (TN[t] > MAXN) { fprintf(stderr, "torus too big\n"); return 1; }
        nbr[t] = malloc(sizeof(int) * TN[t] * 4); slotn[t] = malloc(sizeof(int) * TN[t] * 12); occ[t] = calloc(TN[t], 1);
        for (int y = 0; y < TR[t]; y++) for (int x = 0; x < TC[t]; x++) {
            int p = x + y * TC[t];
            for (int d = 0; d < 4; d++) nbr[t][p * 4 + d] = ((x + DX[d] + TC[t]) % TC[t]) + ((y + DY[d] + TR[t]) % TR[t]) * TC[t];
            for (int s = 0; s < 12; s++) slotn[t][p * 12 + s] = ((x + slotx[s] + 2 * TC[t]) % TC[t]) + ((y + sloty[s] + 2 * TR[t]) % TR[t]) * TC[t];
        }
    }
    int CAPX = CAP + MAXSUCC + 8;
    states = malloc(sizeof(St) * CAPX); expd = malloc(sizeof(int) * CAPX); nsucc = malloc(sizeof(int) * CAPX);
    POOLSZ = CAPX * 32; pool = malloc(sizeof(int) * POOLSZ);
    exptrail = malloc(sizeof(int) * CAPX);
    mark = calloc(CAPX, sizeof(int)); prv = malloc(sizeof(int) * CAPX); bq = malloc(sizeof(int) * CAPX);
    indeg = malloc(sizeof(int) * CAPX); kq = malloc(sizeof(int) * CAPX);
    HSZ = 1; while (HSZ < 4 * CAPX) HSZ <<= 1;
    hkeys = malloc(sizeof(uint64_t) * HSZ); hval = malloc(sizeof(int) * HSZ);
    for (int i = 0; i < HSZ; i++) hval[i] = -1;
    printf("# NR=%d chiral=%d swap_ok=%d cap=%d reps=%d force0=%d tori:", NR, CHIRAL, SWAP_OK, CAP, nrep, FORCE0);
    for (int t = 0; t < NT; t++) printf(" %dx%d", TC[t], TR[t]);
    printf("\n"); fflush(stdout);
    char line[1024];
    long long totnodes = 0; int nfound = 0, nlines = 0;
    while (fgets(line, sizeof line, stdin)) {
        if (line[0] == '#' || line[0] == '\n') continue;
        int xy[2 * MAXR], k = 0; char *p = line, *e;
        while (k < 2 * NR) { long z = strtol(p, &e, 10); if (e == p) break; xy[k++] = (int)z; p = e; }
        if (k < 2 * NR) continue;
        clock_t t0 = clock();
        for (int i = 0; i < nrep; i++) rules[i] = preset[i];
        nseen = 0; nexptrail = 0; poolp = 0; nodes = 0; caphits = 0; nsols = 0;
        int *wl = malloc(sizeof(int) * (CAP + 64));
        int nwl = 0, bad = 0;
        for (int t = 0; t < NT; t++) {
            St s; s.t = t;
            for (int i = 0; i < NR; i++)
                s.r[i] = (uint16_t)(((xy[2 * i] % TC[t]) + TC[t]) % TC[t] + (((xy[2 * i + 1] % TR[t]) + TR[t]) % TR[t]) * TC[t]);
            sortr(s.r);
            for (int i = 0; i + 1 < NR; i++) if (s.r[i] == s.r[i + 1]) bad = 1;
            if (!bad) wl[nwl++] = add_state(&s);
        }
        if (!bad) solve(wl, nwl);
        undo(0, 0, 0);
        free(wl);
        double sec = (double)(clock() - t0) / CLOCKS_PER_SEC;
        line[strcspn(line, "\n")] = 0;
        printf("INIT %s | nodes %lld sols %lld caphits %lld %.2fs%s\n", line, nodes, nsols, caphits, sec, bad ? " BADINIT" : "");
        fflush(stdout);
        totnodes += nodes; nfound += nsols > 0; nlines++;
    }
    printf("# done inits=%d with_solution=%d total_nodes=%lld\n", nlines, nfound, totnodes);
    return 0;
}
