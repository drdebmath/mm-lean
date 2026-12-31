/* tsearch.c -- independent C re-implementation of the lazy exhaustive synthesis
 * of search.py, for 3 robots, NC colours, visibility 1, FSYNC, on tori.
 *
 * Model (Darwich et al., TCS 2023):
 *   view = own colour + states of the 4 neighbours (0 = empty, 1..NC = colour).
 *   Each round the adversary applies an arbitrary element of D4 (C4 with
 *   chirality) to each robot's view independently (self-inconsistent robots).
 *   WLOG the rule table is D4-equivariant: it is defined on orbit representatives
 *   and the adversary picks the global move among the images of the
 *   representative's move under the stabiliser of the view.
 *   No two robots may share a node (fatal).  Unless -swap is given, two robots
 *   may not swap along an edge either (exclusive algorithms).
 *   Perpetual exploration from init I: for every node v, the reachable state
 *   graph restricted to states not occupying v is acyclic.
 *
 * Search: depth-first over rule tables, a rule being fixed only when a
 * reachable state needs it.  Pruning: possible collision; a newly closed cycle
 * that misses a node; a cap on the number of reachable states (cap hits are
 * reported; a run with 0 cap hits is exhaustive).
 *
 * Usage: tsearch [-c NC] [-chiral] [-swap] [-cap N] [-sols K] -t C R [-t C R ...]
 *   then one initial shape per stdin line: "x y c x y c x y c" (c in 1..NC);
 *   the shape is placed on every torus (joint search).  Lines starting with #
 *   are ignored.  Output: one result line per shape, plus SOL lines.
 * Further options:
 *   -T C R FILE   joint search with INDEPENDENT initial configurations: torus 0's
 *                 starts come from stdin (one search per line), torus t>0 tries
 *                 every start of FILE (gen_pair.py ... nocolsym).
 *   -preset FILE  fix rules (lines "own E N W S move colour", move -1 = idle).
 *   -fixed        never add rules (check a complete table; success = sols 1).
 *   -rev          try actions in reverse order (moves before Idle).
 *   Progress ("..nodes") goes to stderr every 2^24 search nodes.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

#define MAXT 32
#define MAXN 1700
#define MAXV 4096
#define MAXREP 1024

static int NC = 2, CHIRAL = 0, SWAP_OK = 0, CAP = 6000, MAXSOLS = 1;
static int INDEP = 0;
static int FIXED = 0;
static int REV = 0;                   /* -rev: try actions in reverse order (moves before idle) */                 /* -fixed: never add rules (check a complete table) */                 /* independent initial configuration per torus */
static int ninit[MAXT]; static int (*inits[MAXT])[9];
static int preset[MAXREP];            /* preset rules (-1 = free) */

/* ---------- group and views ---------- */
static int NG;
static int Gk[8], Gr[8];
static int gapp(int g, int d) { return Gr[g] ? ((Gk[g] - d) % 4 + 4) % 4 : (d + Gk[g]) % 4; }
static int ginv(int g, int d) { for (int e = 0; e < 4; e++) if (gapp(g, e) == d) return e; return -1; }

static int B;            /* NC+1 */
static int NV;           /* number of view codes */
static int vcode(int own, const int nb[4]) { int x = own - 1; for (int d = 0; d < 4; d++) x = x * B + nb[d]; return x; }
static void vdecode(int x, int *own, int nb[4]) { for (int d = 3; d >= 0; d--) { nb[d] = x % B; x /= B; } *own = x + 1; }
static int tview(int g, int x) {
    int own, nb[4], nn[4]; vdecode(x, &own, nb);
    for (int d = 0; d < 4; d++) nn[gapp(g, d)] = nb[d];
    return vcode(own, nn);
}
static int canonv[MAXV];     /* view -> rep index */
static int ngs[MAXV], gsl[MAXV][8]; /* g with g(v) = rep */
static int nrep, repv[MAXREP];
static int nact[MAXREP], actm[MAXREP][16], actc[MAXREP][16]; /* move 4 = idle */
/* global options for view v and action a of its rep */
static int nopt[MAXV][16], optm[MAXV][16][4], optc[MAXV][16][4];

static void init_views(void) {
    NG = 0;
    for (int r = 0; r < (CHIRAL ? 1 : 2); r++) for (int k = 0; k < 4; k++) { Gk[NG] = k; Gr[NG] = r; NG++; }
    B = NC + 1; NV = NC * B * B * B * B;
    if (NV > MAXV) { fprintf(stderr, "too many views\n"); exit(1); }
    int repof[MAXV];
    for (int x = 0; x < NV; x++) repof[x] = -1;
    nrep = 0;
    for (int x = 0; x < NV; x++) {
        int own, nb[4]; vdecode(x, &own, nb);
        int occ = 0; for (int d = 0; d < 4; d++) occ += nb[d] != 0;
        if (occ > 2) { canonv[x] = -1; continue; }
        int best = 1 << 30;
        for (int g = 0; g < NG; g++) { int y = tview(g, x); if (y < best) best = y; }
        if (repof[best] < 0) { repof[best] = nrep; repv[nrep++] = best; }
        canonv[x] = repof[best];
        ngs[x] = 0;
        for (int g = 0; g < NG; g++) if (tview(g, x) == best) gsl[x][ngs[x]++] = g;
    }
    /* actions of each rep: moves None + one per stabiliser orbit of directions, x colours */
    for (int i = 0; i < nrep; i++) {
        int v = repv[i], moves[5], nm = 0, seen[4] = {0, 0, 0, 0};
        moves[nm++] = 4;
        for (int d = 0; d < 4; d++) {
            if (seen[d]) continue;
            for (int j = 0; j < ngs[v]; j++) seen[gapp(gsl[v][j], d)] = 1;
            moves[nm++] = d;
        }
        nact[i] = 0;
        for (int m = 0; m < nm; m++) for (int c = 1; c <= NC; c++) {
            actm[i][nact[i]] = moves[m]; actc[i][nact[i]] = c; nact[i]++;
        }
    }
    for (int x = 0; x < NV; x++) {
        if (canonv[x] < 0) continue;
        int i = canonv[x];
        for (int a = 0; a < nact[i]; a++) {
            int m = actm[i][a], c = actc[i][a], n = 0, got[5] = {0, 0, 0, 0, 0};
            if (m == 4) { optm[x][a][0] = 4; optc[x][a][0] = c; n = 1; }
            else for (int j = 0; j < ngs[x]; j++) {
                int gm = ginv(gsl[x][j], m);
                if (!got[gm]) { got[gm] = 1; optm[x][a][n] = gm; optc[x][a][n] = c; n++; }
            }
            nopt[x][a] = n;
        }
    }
}

/* ---------- tori ---------- */
static int NT;
static int TC[MAXT], TR[MAXT], TN[MAXT];
static int nbr[MAXT][MAXN][4];
static const int DX[4] = {1, 0, -1, 0}, DY[4] = {0, 1, 0, -1};

/* state: torus index + 3 robot codes r = p*NC + (c-1), sorted */
typedef struct { uint8_t t; uint16_t r[3]; } St;
static uint64_t skey(const St *s) { return ((uint64_t)s->t << 48) | ((uint64_t)s->r[0] << 32) | ((uint64_t)s->r[1] << 16) | s->r[2]; }

/* ---------- search data with trail undo ---------- */
static int rules[MAXREP];             /* action index or -1 */
static St *states;                    /* lid -> state */
static int nseen;
static uint64_t *hkeys; static int *hval; static int HSZ;
static int *expd;                     /* lid -> succ start or -1 */
static int *nsucc;
static int *pool; static int poolp, POOLSZ;
static int *exptrail; static int nexptrail;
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
static void hdel(uint64_t k) { /* only valid for the most recently inserted live key (LIFO) */
    uint64_t h = (k * 0x9E3779B97F4A7C15ULL) >> 20; int i = (int)(h & (HSZ - 1));
    while (hkeys[i] != k || hval[i] < 0) i = (i + 1) & (HSZ - 1);
    hval[i] = -1;
}
static int add_state(const St *s) { int id = nseen++; states[id] = *s; hins(skey(s), id); expd[id] = -1; return id; }

static void undo(int mseen, int mexp, int mpool) {
    while (nexptrail > mexp) { int l = exptrail[--nexptrail]; expd[l] = -1; }
    while (nseen > mseen) { nseen--; hdel(skey(&states[nseen])); }
    poolp = mpool;
}

/* successors: returns number (>=0), -1 collision, -2-rep undefined rule */
#define MAXSUCC 256
static St sbuf[MAXSUCC];
static int successors(const St *s) {
    int t = s->t, pos[3], col[3], occ[MAXN];
    for (int i = 0; i < 3; i++) { pos[i] = s->r[i] / NC; col[i] = s->r[i] % NC + 1; }
    /* occupancy lookup via small scan */
    int vw[3];
    for (int i = 0; i < 3; i++) {
        int nb[4];
        for (int d = 0; d < 4; d++) {
            int q = nbr[t][pos[i]][d]; nb[d] = 0;
            for (int j = 0; j < 3; j++) if (j != i && pos[j] == q) nb[d] = col[j];
        }
        vw[i] = vcode(col[i], nb);
    }
    (void)occ;
    int no[3], om[3][4], oc[3][4];
    for (int i = 0; i < 3; i++) {
        int rp = canonv[vw[i]];
        if (rules[rp] < 0) return -2 - rp;
        int a = rules[rp];
        no[i] = nopt[vw[i]][a];
        for (int k = 0; k < no[i]; k++) { om[i][k] = optm[vw[i]][a][k]; oc[i][k] = optc[vw[i]][a][k]; }
    }
    int n = 0;
    for (int a = 0; a < no[0]; a++) for (int b = 0; b < no[1]; b++) for (int c = 0; c < no[2]; c++) {
        int ch[3] = {a, b, c}, dst[3], nc[3];
        for (int i = 0; i < 3; i++) {
            int m = om[i][ch[i]];
            dst[i] = (m == 4) ? pos[i] : nbr[t][pos[i]][m];
            nc[i] = oc[i][ch[i]];
        }
        if (dst[0] == dst[1] || dst[0] == dst[2] || dst[1] == dst[2]) return -1;
        if (!SWAP_OK)
            for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++)
                if (i != j && dst[i] == pos[j] && dst[j] == pos[i]) return -1;
        int r[3];
        for (int i = 0; i < 3; i++) r[i] = dst[i] * NC + nc[i] - 1;
        /* sort 3 */
        if (r[0] > r[1]) { int x = r[0]; r[0] = r[1]; r[1] = x; }
        if (r[1] > r[2]) { int x = r[1]; r[1] = r[2]; r[2] = x; }
        if (r[0] > r[1]) { int x = r[0]; r[0] = r[1]; r[1] = x; }
        St ns; ns.t = (uint8_t)t; ns.r[0] = r[0]; ns.r[1] = r[1]; ns.r[2] = r[2];
        int dup = 0;
        for (int k = 0; k < n; k++) if (skey(&sbuf[k]) == skey(&ns)) { dup = 1; break; }
        if (!dup) sbuf[n++] = ns;
    }
    return n;
}

/* BFS scratch */
static int *mark, *prv, *bq; static int gen = 1;

/* edge s->t just added (t already seen). If t reaches s via expanded states,
 * check whether that cycle covers all nodes; return 1 if it misses one. */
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
        for (int i = 0; i < 3; i++) { int p = states[u].r[i] / NC; if (!cov[p]) { cov[p] = 1; nc++; } }
        if (u == t) break;
        u = prv[u];
        if (u < 0) break;
    }
    return nc < N;
}

/* final check: all seen states are expanded; for each torus and node v the
 * subgraph of states (of that torus) not occupying v must be acyclic. */
static int *indeg, *kq;
static int final_ok(int tlo, int thi) {
    for (int tor = tlo; tor <= thi; tor++)
        for (int v = 0; v < TN[tor]; v++) {
            int cnt = 0, tot = 0, qt = 0;
            for (int l = 0; l < nseen; l++) indeg[l] = -1;
            for (int l = 0; l < nseen; l++) {
                if (states[l].t != tor) continue;
                int in = 1; for (int i = 0; i < 3; i++) if (states[l].r[i] / NC == v) in = 0;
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
    fprintf(f, "{");
    int first = 1;
    for (int i = 0; i < nrep; i++) if (rules[i] >= 0) {
        int own, nb[4]; vdecode(repv[i], &own, nb);
        int m = actm[i][rules[i]], c = actc[i][rules[i]];
        fprintf(f, "%s(%d, %d, %d, %d, %d): (", first ? "" : ", ", own, nb[0], nb[1], nb[2], nb[3]);
        if (m == 4) fprintf(f, "None"); else fprintf(f, "%d", m);
        fprintf(f, ", %d)", c);
        first = 0;
    }
    fprintf(f, "}");
}

/* returns 1 to stop the whole search */
static int add_init(int t, const int *xyc);
static int solve(int *wl, int nwl, int curT) {
    nodes++;
    if ((nodes & ((1 << 24) - 1)) == 0) { fprintf(stderr, "  ..nodes %lld seen %d\n", nodes, nseen); }
    while (nwl > 0) {
        int s = wl[--nwl];
        if (expd[s] >= 0) continue;
        int n = successors(&states[s]);
        if (n == -1) return 0;
        if (n <= -2 && FIXED) return 0;
        if (n <= -2) {
            int rp = -2 - n;
            int *cw = malloc(sizeof(int) * (nwl + 1 + CAP + 16));
            for (int aa = 0; aa < nact[rp]; aa++) {
                int a = REV ? nact[rp] - 1 - aa : aa;
                int ms = nseen, me = nexptrail, mp = poolp;
                memcpy(cw, wl, sizeof(int) * nwl); cw[nwl] = s;
                rules[rp] = a;
                int stop = solve(cw, nwl + 1, curT);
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
        /* insert successors */
        St loc[MAXSUCC]; memcpy(loc, sbuf, sizeof(St) * n);
        for (int k = 0; k < n; k++) {
            int id = hfind(skey(&loc[k]));
            if (id < 0) {
                if (nseen >= CAP) { caphits++; return 0; }
                id = add_state(&loc[k]);
                pool[base + k] = id;
                wl[nwl++] = id;
            } else {
                pool[base + k] = id;
            }
        }
        for (int k = 0; k < n; k++) {
            int id = pool[base + k];
            if (id < nseen && expd[id] >= 0 && id != s) { if (bad_cycle(s, id)) return 0; }
            else if (id == s) { if (bad_cycle(s, id)) return 0; }
        }
    }
    if (INDEP) {
        if (!final_ok(curT, curT)) return 0;
        if (curT + 1 < NT) {
            int t = curT + 1; int *w = malloc(sizeof(int) * (CAP + 64));
            for (int i = 0; i < ninit[t]; i++) {
                int ms = nseen, me = nexptrail, mp = poolp;
                w[0] = add_init(t, inits[t][i]);
                int stop = w[0] < 0 ? 0 : solve(w, 1, t);
                undo(ms, me, mp);
                if (stop) { free(w); return 1; }
            }
            free(w);
            return 0;
        }
    } else if (!final_ok(0, NT - 1)) return 0;
    nsols++;
    printf("SOL "); print_rules(stdout); printf("\n"); fflush(stdout);
    return nsols >= MAXSOLS;
}

/* place shape xyc (x y c x3) on torus t; returns lid or -1 if invalid */
static int add_init(int t, const int *xyc) {
    int r[3];
    for (int i = 0; i < 3; i++) {
        int x = xyc[3 * i], y = xyc[3 * i + 1], c = xyc[3 * i + 2];
        int p = ((x % TC[t]) + TC[t]) % TC[t] + (((y % TR[t]) + TR[t]) % TR[t]) * TC[t];
        r[i] = p * NC + c - 1;
    }
    if (r[0] / NC == r[1] / NC || r[0] / NC == r[2] / NC || r[1] / NC == r[2] / NC) return -1;
    for (int a = 0; a < 2; a++) for (int b = 0; b < 2 - a; b++) if (r[b] > r[b + 1]) { int z = r[b]; r[b] = r[b + 1]; r[b + 1] = z; }
    St s; s.t = t; s.r[0] = r[0]; s.r[1] = r[1]; s.r[2] = r[2];
    return add_state(&s);
}
static int read_inits(const char *fn, int (**out)[9]) {
    FILE *f = fopen(fn, "r"); if (!f) { perror(fn); exit(1); }
    int n = 0, capn = 1024; int (*a)[9] = malloc(sizeof(int[9]) * capn);
    char line[1024];
    while (fgets(line, sizeof line, f)) {
        if (line[0] == '#') continue;
        int *z = a[n];
        if (sscanf(line, "%d %d %d %d %d %d %d %d %d", z, z + 1, z + 2, z + 3, z + 4, z + 5, z + 6, z + 7, z + 8) == 9) {
            n++; if (n == capn) { capn *= 2; a = realloc(a, sizeof(int[9]) * capn); }
        }
    }
    fclose(f); *out = a; return n;
}
/* preset file: lines "own e n w s move colour" in global orientation, move -1 = idle */
static void read_preset(const char *fn) {
    FILE *f = fopen(fn, "r"); if (!f) { perror(fn); exit(1); }
    char line[256];
    while (fgets(line, sizeof line, f)) {
        int own, nb[4], m, c;
        if (line[0] == '#' || sscanf(line, "%d %d %d %d %d %d %d", &own, nb, nb + 1, nb + 2, nb + 3, &m, &c) != 7) continue;
        int v = vcode(own, nb), rp = canonv[v], g = gsl[v][0];
        int lm = (m < 0) ? 4 : gapp(g, m), found = -1;
        for (int a = 0; a < nact[rp]; a++) {
            if (actc[rp][a] != c) continue;
            int am = actm[rp][a];
            if (am == 4 || lm == 4) { if (am == lm) found = a; continue; }
            int vv = repv[rp];
            for (int j = 0; j < ngs[vv]; j++) if (gapp(gsl[vv][j], am) == lm) found = a;
        }
        if (found < 0) { fprintf(stderr, "preset: no action\n"); exit(1); }
        if (preset[rp] >= 0 && preset[rp] != found) { fprintf(stderr, "preset: conflict\n"); exit(1); }
        preset[rp] = found;
    }
    fclose(f);
}

int main(int argc, char **argv) {
    const char *presetfn = NULL, *initfn[MAXT];
    NT = 0;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "-c")) NC = atoi(argv[++i]);
        else if (!strcmp(argv[i], "-chiral")) CHIRAL = 1;
        else if (!strcmp(argv[i], "-swap")) SWAP_OK = 1;
        else if (!strcmp(argv[i], "-cap")) CAP = atoi(argv[++i]);
        else if (!strcmp(argv[i], "-sols")) MAXSOLS = atoi(argv[++i]);
        else if (NT >= MAXT && (!strcmp(argv[i], "-t") || !strcmp(argv[i], "-T"))) { fprintf(stderr, "too many tori\n"); return 1; }
        else if (!strcmp(argv[i], "-t")) { TC[NT] = atoi(argv[++i]); TR[NT] = atoi(argv[++i]); initfn[NT] = NULL; NT++; }
        else if (!strcmp(argv[i], "-T")) { TC[NT] = atoi(argv[++i]); TR[NT] = atoi(argv[++i]); initfn[NT] = argv[++i]; NT++; INDEP = 1; }
        else if (!strcmp(argv[i], "-preset")) presetfn = argv[++i];
        else if (!strcmp(argv[i], "-fixed")) FIXED = 1;
        else if (!strcmp(argv[i], "-rev")) REV = 1;
        else { fprintf(stderr, "bad arg %s\n", argv[i]); return 1; }
    }
    if (NT == 0) { fprintf(stderr, "need -t C R\n"); return 1; }
    init_views();
    for (int i = 0; i < nrep; i++) preset[i] = -1;
    if (presetfn) read_preset(presetfn);
    for (int t = 0; t < NT; t++) {
        TN[t] = TC[t] * TR[t];
        if (TN[t] > MAXN) { fprintf(stderr, "torus too big\n"); return 1; }
        for (int y = 0; y < TR[t]; y++) for (int x = 0; x < TC[t]; x++)
            for (int d = 0; d < 4; d++)
                nbr[t][x + y * TC[t]][d] = ((x + DX[d] + TC[t]) % TC[t]) + ((y + DY[d] + TR[t]) % TR[t]) * TC[t];
    }
    int CAPX = CAP + MAXSUCC + 8;
    states = malloc(sizeof(St) * CAPX); expd = malloc(sizeof(int) * CAPX); nsucc = malloc(sizeof(int) * CAPX);
    POOLSZ = CAPX * 64; pool = malloc(sizeof(int) * POOLSZ);
    exptrail = malloc(sizeof(int) * CAPX);
    mark = calloc(CAPX, sizeof(int)); prv = malloc(sizeof(int) * CAPX); bq = malloc(sizeof(int) * CAPX);
    indeg = malloc(sizeof(int) * CAPX); kq = malloc(sizeof(int) * CAPX);
    HSZ = 1; while (HSZ < 4 * CAPX) HSZ <<= 1;
    hkeys = malloc(sizeof(uint64_t) * HSZ); hval = malloc(sizeof(int) * HSZ);
    for (int i = 0; i < HSZ; i++) hval[i] = -1;
    printf("# NC=%d chiral=%d swap_ok=%d cap=%d reps=%d indep=%d preset=%s tori:", NC, CHIRAL, SWAP_OK, CAP, nrep, INDEP, presetfn ? presetfn : "-");
    for (int t = 0; t < NT; t++) printf(" %dx%d", TC[t], TR[t]);
    printf("\n"); fflush(stdout);
    if (INDEP) {
        /* independent initial configurations: torus 0's inits are taken from
         * stdin (so they can be split over processes); torus t>0 from its file */
        for (int t = 1; t < NT; t++) { ninit[t] = read_inits(initfn[t], &inits[t]); printf("# torus %d: %d inits from %s\n", t, ninit[t], initfn[t]); }
        if (NT > 1 && !initfn[0]) { fprintf(stderr, "-T needed for all tori\n"); return 1; }
    }
    char line[1024];
    long long totnodes = 0; int nfound = 0, nlines = 0;
    while (fgets(line, sizeof line, stdin)) {
        if (line[0] == '#' || line[0] == '\n') continue;
        int x[3], y[3], c[3];
        if (sscanf(line, "%d %d %d %d %d %d %d %d %d", &x[0], &y[0], &c[0], &x[1], &y[1], &c[1], &x[2], &y[2], &c[2]) != 9) continue;
        clock_t t0 = clock();
        for (int i = 0; i < nrep; i++) rules[i] = preset[i];
        nseen = 0; nexptrail = 0; poolp = 0; nodes = 0; caphits = 0; nsols = 0;
        int *wl = malloc(sizeof(int) * (CAP + 64));
        int nwl = 0, bad = 0;
        for (int t = 0; t < (INDEP ? 1 : NT); t++) {
            int r[3];
            for (int i = 0; i < 3; i++) {
                int p = ((x[i] % TC[t]) + TC[t]) % TC[t] + (((y[i] % TR[t]) + TR[t]) % TR[t]) * TC[t];
                r[i] = p * NC + c[i] - 1;
            }
            if (r[0] / NC == r[1] / NC || r[0] / NC == r[2] / NC || r[1] / NC == r[2] / NC) bad = 1;
            for (int a = 0; a < 2; a++) for (int b = 0; b < 2 - a; b++) if (r[b] > r[b + 1]) { int z = r[b]; r[b] = r[b + 1]; r[b + 1] = z; }
            St s; s.t = t; s.r[0] = r[0]; s.r[1] = r[1]; s.r[2] = r[2];
            wl[nwl++] = add_state(&s);
        }
        int stop = bad ? 0 : solve(wl, nwl, 0);
        (void)stop;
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
