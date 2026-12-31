/* indep.c -- an independent second implementation of the exhaustive search for
 * 3 robots, NC colours, visibility 1, FSYNC, no chirality (self-inconsistent),
 * written from the definitions of Darwich et al. (TCS 2023, Sec. 3) without
 * reusing tsearch.c.  Differences from tsearch.c, on purpose:
 *   - the adversary is simulated literally: for every robot and every frame
 *     f in D4 (8 elements; 4 with -chiral) the robot computes T(f(V)) and
 *     moves f^{-1}(d).  T is defined on canonical views (lexicographically
 *     least image) and transported to the other views of the orbit by the
 *     first group element that maps them to the canonical view.  (This T is
 *     D4-equivariant, which loses no generality.)
 *   - every action (Idle, E, N, W, S) x colour is tried at every canonical
 *     view, except a move whose set of global moves (computed by simulating
 *     all 8 frames on the canonical view) equals that of a smaller move;
 *   - initial configurations: every configuration with a robot on node 0
 *     (translation is the only symmetry used), every colouring;
 *   - the final test is per node v: the reachable graph minus the states
 *     occupying v must be acyclic (iterative DFS, three colours).
 * Pruning (sound): any reachable state whose successor set contains a
 * collision or an edge swap (unless -swap) kills the branch; a cycle of
 * fully expanded states whose robots miss a node kills the branch.
 * Usage: indep [-c NC] [-chiral] [-swap] [-cap N] C R      (all initial configurations)
 *        indep ... C R x1 y1 c1 x2 y2 c2 x3 y3 c3          (one initial configuration)
 * Output: one line per initial configuration "x y c x y c x y c : SOL|none|CAP".
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define MAXCODE 8192
static int NC = 2, CHIRAL = 0, SWAP = 0, CAP = 200000, C, R, N;
static int nb[2000][4];
/* directions 0=E 1=N 2=W 3=S. Group element (k, refl): d -> refl ? (k - d) : (d + k) mod 4 */
static int NGR;
static int act_dir(int g, int d) { int k = g % 4, r = g / 4; return r ? ((k - d) % 4 + 4) % 4 : (d + k) % 4; }
static int inv_dir(int g, int d) { for (int e = 0; e < 4; e++) if (act_dir(g, e) == d) return e; return -1; }

/* a view: own colour o (1..NC) and neighbour contents s[4] (0 or colour) */
static int enc(int o, const int *s) { int x = o; for (int d = 0; d < 4; d++) x = x * (NC + 1) + s[d]; return x; }
static void apply(int g, const int *s, int *t) { for (int d = 0; d < 4; d++) t[act_dir(g, d)] = s[d]; }
/* canonical code of a view, and the first g with g(view) = canonical */
static int ccode[MAXCODE], cg[MAXCODE], cready[MAXCODE];
static void canon(int o, const int *s, int *code, int *gfirst) {
    int e = enc(o, s);
    if (cready[e]) { *code = ccode[e]; *gfirst = cg[e]; return; }
    int best = -1, bg = -1, t[4];
    for (int g = 0; g < NGR; g++) { apply(g, s, t); int c = enc(o, t); if (best < 0 || c < best) { best = c; bg = g; } }
    *code = best; *gfirst = bg; ccode[e] = best; cg[e] = bg; cready[e] = 1;
}

static int rule_m[MAXCODE], rule_c[MAXCODE];   /* rule_m: -1 undefined, 0..3 move, 4 idle (in canonical frame) */

typedef struct { int p[3], c[3]; } Conf;          /* sorted by p */
static void norm(Conf *x) {
    for (int i = 0; i < 3; i++) for (int j = i + 1; j < 3; j++)
        if (x->p[j] < x->p[i]) { int t = x->p[i]; x->p[i] = x->p[j]; x->p[j] = t; t = x->c[i]; x->c[i] = x->c[j]; x->c[j] = t; }
}
static uint64_t key(const Conf *x) { uint64_t k = 0; for (int i = 0; i < 3; i++) k = k * 4096 * 4 + (uint64_t)(x->p[i] * 4 + x->c[i]); return k; }

/* successor computation: 0 ok (fills out[], *no), 1 collision/swap, 2 undefined (sets *need) */
#define MAXS 600
static int succ(const Conf *x, Conf *out, int *no, int *need) {
    int nopt[3], optp[3][8], optc[3][8];
    for (int i = 0; i < 3; i++) {
        int s[4];
        for (int d = 0; d < 4; d++) { s[d] = 0; for (int j = 0; j < 3; j++) if (j != i && x->p[j] == nb[x->p[i]][d]) s[d] = x->c[j]; }
        nopt[i] = 0;
        for (int f = 0; f < NGR; f++) {          /* adversary frame f: local view f(V) */
            int L[4]; apply(f, s, L);
            int code, g; canon(x->c[i], L, &code, &g);   /* g(L) = canonical */
            if (rule_m[code] < 0) { *need = code; return 2; }
            int m = rule_m[code], dst;
            if (m == 4) dst = x->p[i];
            else { int ml = inv_dir(g, m);        /* move in the frame of L */
                   int mg = inv_dir(f, ml);       /* global move f^{-1} */
                   dst = nb[x->p[i]][mg]; }
            int dup = 0;
            for (int k = 0; k < nopt[i]; k++) if (optp[i][k] == dst && optc[i][k] == rule_c[code]) dup = 1;
            if (!dup) { optp[i][nopt[i]] = dst; optc[i][nopt[i]] = rule_c[code]; nopt[i]++; }
        }
    }
    *no = 0;
    for (int a = 0; a < nopt[0]; a++) for (int b = 0; b < nopt[1]; b++) for (int e = 0; e < nopt[2]; e++) {
        int ch[3] = {a, b, e}; Conf y;
        for (int i = 0; i < 3; i++) { y.p[i] = optp[i][ch[i]]; y.c[i] = optc[i][ch[i]]; }
        if (y.p[0] == y.p[1] || y.p[0] == y.p[2] || y.p[1] == y.p[2]) return 1;
        if (!SWAP) for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++)
            if (i != j && y.p[i] == x->p[j] && y.p[j] == x->p[i]) return 1;
        norm(&y);
        int dup = 0; for (int k = 0; k < *no; k++) if (key(&out[k]) == key(&y)) dup = 1;
        if (!dup) out[(*no)++] = y;
    }
    return 0;
}

/* ---- state store with undo ---- */
static Conf *st; static int ns; static int *ex_start, *ex_n; static int *edges; static int ne;
static uint64_t *hk; static int *hv; static int HS;
static int look(uint64_t k) { int i = (int)((k * 11400714819323198485ULL) >> 40) & (HS - 1); while (hv[i] >= 0) { if (hk[i] == k) return hv[i]; i = (i + 1) & (HS - 1); } return -1; }
static void ins(uint64_t k, int v) { int i = (int)((k * 11400714819323198485ULL) >> 40) & (HS - 1); while (hv[i] >= 0) i = (i + 1) & (HS - 1); hk[i] = k; hv[i] = v; }
static void del(uint64_t k) { int i = (int)((k * 11400714819323198485ULL) >> 40) & (HS - 1); while (!(hv[i] >= 0 && hk[i] == k)) i = (i + 1) & (HS - 1); hv[i] = -1;
    /* re-insert the rest of the cluster (linear probing deletion) */
    int j = (i + 1) & (HS - 1);
    while (hv[j] >= 0) { uint64_t kk = hk[j]; int vv = hv[j]; hv[j] = -1; ins(kk, vv); j = (j + 1) & (HS - 1); } }
static int newstate(const Conf *x) { st[ns] = *x; ex_start[ns] = -1; ins(key(x), ns); return ns++; }

static int *seenmark, stampv = 0, *par;
/* is there a path t ->* s through expanded states? if so check coverage of that cycle */
static int cycle_misses(int s, int t) {
    stampv++;
    static int *q = NULL; if (!q) q = malloc(sizeof(int) * (CAP + MAXS + 8)); int h = 0, tl = 0, found = 0;
    q[tl++] = t; seenmark[t] = stampv; par[t] = -1;
    if (t == s) found = 1;
    while (h < tl && !found) {
        int u = q[h++]; if (ex_start[u] < 0) continue;
        for (int k = 0; k < ex_n[u]; k++) { int w = edges[ex_start[u] + k];
            if (seenmark[w] != stampv) { seenmark[w] = stampv; par[w] = u; q[tl++] = w; if (w == s) { found = 1; break; } } }
    }
    if (!found) return 0;
    char cov[2000]; memset(cov, 0, N);
    for (int u = s; u >= 0; u = (u == t) ? -1 : par[u]) for (int i = 0; i < 3; i++) cov[st[u].p[i]] = 1;
    for (int v = 0; v < N; v++) if (!cov[v]) return 1;
    return 0;
}

static int acyclic_without(int v) {     /* iterative DFS over states not occupying v */
    char *col = calloc(ns, 1); int *stk = malloc(sizeof(int) * ns), *it = malloc(sizeof(int) * ns), ok = 1;
    for (int r = 0; r < ns && ok; r++) {
        if (col[r] || st[r].p[0] == v || st[r].p[1] == v || st[r].p[2] == v) continue;
        int sp = 0; stk[sp] = r; it[sp] = 0; col[r] = 1; sp++;
        while (sp && ok) {
            int u = stk[sp - 1];
            if (it[sp - 1] < ex_n[u]) {
                int w = edges[ex_start[u] + it[sp - 1]++];
                if (st[w].p[0] == v || st[w].p[1] == v || st[w].p[2] == v) continue;
                if (col[w] == 1) ok = 0;
                else if (col[w] == 0) { col[w] = 1; stk[sp] = w; it[sp] = 0; sp++; }
            } else { col[u] = 2; sp--; }
        }
    }
    free(col); free(stk); free(it); return ok;
}

static int *tr, ntr;
/* move m at canonical view 'code' is redundant if a smaller move (or idle, 4 counts as -1)
 * gives the same set of global moves for a robot whose global view is the canonical view,
 * computed by simulating all adversary frames (the same rule as in succ()). */
static void gmoves(int code, int m, int *set) {
    int x = code, s[4]; for (int d = 3; d >= 0; d--) { s[d] = x % (NC + 1); x /= (NC + 1); } int o = x;
    for (int d = 0; d < 5; d++) set[d] = 0;
    for (int f = 0; f < NGR; f++) { int L[4]; apply(f, s, L); int cc, g; canon(o, L, &cc, &g);
        if (m == 4) set[4] = 1; else set[inv_dir(f, inv_dir(g, m))] = 1; }
}
static int redundant(int code, int m) {
    int a[5], b[5]; gmoves(code, m, a);
    for (int m2 = 0; m2 < m; m2++) { gmoves(code, m2, b); if (!memcmp(a, b, sizeof a)) return 1; }
    return 0;
}
static long long nodes; static int capped, found;
static Conf sb[MAXS];
static void search(void) {
    nodes++; if ((nodes & 0xFFFFF) == 0) fprintf(stderr, "  ..nodes %lld ns %d\n", nodes, ns);
    /* expand all unexpanded states (in index order) until stuck */
    for (int u = 0; u < ns; u++) {
        if (ex_start[u] >= 0) continue;
        int no, need, r = succ(&st[u], sb, &no, &need);
        if (r == 1) return;
        if (r == 2) {
            int ms = ns, me = ne, mt = ntr;
            for (int m = 0; m <= 4 && !found; m++) {
                if (redundant(need, m)) continue;
                for (int c = 1; c <= NC && !found; c++) {
                    rule_m[need] = m; rule_c[need] = c;
                    search();
                    while (ntr > mt) ex_start[tr[--ntr]] = -1;     /* undo expansions */
                    while (ns > ms) { ns--; del(key(&st[ns])); }   /* undo new states */
                    ne = me;
                }
            }
            rule_m[need] = -1;
            return;
        }
        ex_start[u] = ne; ex_n[u] = no; tr[ntr++] = u;
        int ids[MAXS];
        for (int k = 0; k < no; k++) {
            int id = look(key(&sb[k]));
            if (id < 0) { if (ns >= CAP) { capped = 1; return; } id = newstate(&sb[k]); }
            ids[k] = id;
        }
        for (int k = 0; k < no; k++) edges[ne++] = ids[k];
        for (int k = 0; k < no; k++) { int w = ids[k]; if ((ex_start[w] >= 0 || w == u) && cycle_misses(u, w)) return; }
    }
    for (int v = 0; v < N; v++) if (!acyclic_without(v)) return;
    found = 1;
    printf("  SOL"); for (int code = 0; code < MAXCODE; code++) if (rule_m[code] >= 0) printf(" [%d:%d,%d]", code, rule_m[code], rule_c[code]); printf("\n");
}

static void run(int x1, int y1, int c1, int x2, int y2, int c2, int x3, int y3, int c3) {
    Conf x = {{x1 + y1 * C, x2 + y2 * C, x3 + y3 * C}, {c1, c2, c3}};
    if (x.p[0] == x.p[1] || x.p[0] == x.p[2] || x.p[1] == x.p[2]) return;
    norm(&x);
    for (int i = 0; i < MAXCODE; i++) rule_m[i] = -1;
    ns = 0; ne = 0; ntr = 0; nodes = 0; capped = 0; found = 0;
    for (int i = 0; i < HS; i++) hv[i] = -1;
    newstate(&x);
    search();
    printf("%d %d %d %d %d %d %d %d %d : %s nodes %lld\n", x1, y1, c1, x2, y2, c2, x3, y3, c3, found ? "SOL" : capped ? "CAP" : "none", nodes);
    fflush(stdout);
}

int main(int argc, char **argv) {
    int a = 1;
    while (a < argc && argv[a][0] == '-') {
        if (!strcmp(argv[a], "-c")) NC = atoi(argv[++a]);
        else if (!strcmp(argv[a], "-chiral")) CHIRAL = 1;
        else if (!strcmp(argv[a], "-swap")) SWAP = 1;
        else if (!strcmp(argv[a], "-cap")) CAP = atoi(argv[++a]);
        a++;
    }
    C = atoi(argv[a]); R = atoi(argv[a + 1]); N = C * R; a += 2;
    NGR = CHIRAL ? 4 : 8;
    const int DX[4] = {1, 0, -1, 0}, DY[4] = {0, 1, 0, -1};
    for (int y = 0; y < R; y++) for (int x = 0; x < C; x++) for (int d = 0; d < 4; d++)
        nb[x + y * C][d] = (x + DX[d] + C) % C + ((y + DY[d] + R) % R) * C;
    int M = CAP + MAXS + 8;
    st = malloc(sizeof(Conf) * M); ex_start = malloc(sizeof(int) * M); ex_n = malloc(sizeof(int) * M);
    tr = malloc(sizeof(int) * M); edges = malloc(sizeof(int) * (size_t)M * 64); seenmark = calloc(M, sizeof(int)); par = malloc(sizeof(int) * M);
    HS = 1; while (HS < 4 * M) HS <<= 1; hk = malloc(sizeof(uint64_t) * HS); hv = malloc(sizeof(int) * HS);
    printf("# indep NC=%d chiral=%d swap=%d cap=%d torus %dx%d\n", NC, CHIRAL, SWAP, CAP, C, R);
    if (argc - a == 9) { int v[9]; for (int i = 0; i < 9; i++) v[i] = atoi(argv[a + i]); run(v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8]); return 0; }
    long long cnt = 0, nsol = 0;
    for (int q2 = 1; q2 < N; q2++) for (int q3 = q2 + 1; q3 < N; q3++)
        for (int c1 = 1; c1 <= NC; c1++) for (int c2 = 1; c2 <= NC; c2++) for (int c3 = 1; c3 <= NC; c3++) {
            run(0, 0, c1, q2 % C, q2 / C, c2, q3 % C, q3 / C, c3); cnt++;
        }
    (void)nsol;
    printf("# done %lld initial configurations\n", cnt);
    return 0;
}
