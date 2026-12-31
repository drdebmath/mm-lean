/* C version of wallgame.py (same semantics), for larger D.
   Local game for three labelled robots near walls / in the open plane, phi = 1, no chirality.
   Phase 1: controller wins if it forces spread > D (starts: every state with spread <= D, all wall contexts;
            the controller may "summon" a wall when a move extends the bounding box from a far context).
   Phase 2: open plane (F/F, no summons): from every safe non-aligned state, can the controller force the
            anchor (bounding-box corner) to Chebyshev distance > R before the configuration is aligned?
   Also prints, for the lost states, the histogram of the isolation of the most isolated robot
   (its Manhattan distance to the nearer of the two others).
   usage: ./wallgame D R [plane] [robust]  (robust: in phase 2 an adversary outcome counts only if
   every wall realisation of it is safe)
   build: cc -O2 -o wallgame wallgame.c                                                                  */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int D, R, PLANE, ROBUST;
static int V, P;                 /* V = D+2 values per coordinate, P = V*V positions */
static long NS;                  /* number of indices */
static unsigned char *validb, *loseb;
#define VALID(i) ((validb[(i)>>3]>>((i)&7))&1)
#define LOSE(i) ((loseb[(i)>>3]>>((i)&7))&1)
#define SETV(i) (validb[(i)>>3] |= (unsigned char)(1u<<((i)&7)))
#define SETL(i) (loseb[(i)>>3] |= (unsigned char)(1u<<((i)&7)))
static const int DR[4] = {-1, 0, 1, 0}, DC[4] = {0, 1, 0, -1};          /* N E S W */
static const int G[8][2][2] = {{{1,0},{0,1}},{{0,-1},{1,0}},{{-1,0},{0,-1}},{{0,1},{-1,0}},
                               {{1,0},{0,-1}},{{-1,0},{0,1}},{{0,1},{1,0}},{{0,-1},{-1,0}}};
static int dirOf(int r, int c) { for (int d = 0; d < 4; d++) if (DR[d] == r && DC[d] == c) return d; return -1; }
static int GACT[8][4];

typedef struct { int r[3], c[3], rc, cc, t; } St;

static int roff(int rc) { return rc == 2 ? D + 1 : 0; }
static long encode(const St *s) {
    long idx = s->rc * 3 + s->cc;
    for (int i = 0; i < 3; i++) {
        int vr = s->r[i] + roff(s->rc), vc = s->c[i] + roff(s->cc);
        if (vr < 0 || vr >= V || vc < 0 || vc >= V) return -1;
        idx = idx * P + vr * V + vc;
    }
    return idx * 3 + s->t;
}
static void decode(long idx, St *s) {
    s->t = idx % 3; idx /= 3;
    for (int i = 2; i >= 0; i--) { int p = idx % P; idx /= P; s->r[i] = p / V; s->c[i] = p % V; }
    s->cc = idx % 3; s->rc = idx / 3;
    for (int i = 0; i < 3; i++) { s->r[i] -= roff(s->rc); s->c[i] -= roff(s->cc); }
}
static int mn(const int *a) { int m = a[0]; if (a[1] < m) m = a[1]; if (a[2] < m) m = a[2]; return m; }
static int mx(const int *a) { int m = a[0]; if (a[1] > m) m = a[1]; if (a[2] > m) m = a[2]; return m; }
static int spread(const St *s) { int a = mx(s->r) - mn(s->r), b = mx(s->c) - mn(s->c); return a > b ? a : b; }
static int aligned(const St *s) { return (s->r[0] == s->r[1] && s->r[1] == s->r[2]) || (s->c[0] == s->c[1] && s->c[1] == s->c[2]); }
static int isValid(const St *s) {
    if (spread(s) > D) return 0;
    int a = mn(s->r), b = mx(s->r);
    if (s->rc == 0 && a != 0) return 0;
    if (s->rc == 1 && (a < 0 || a > 1)) return 0;
    if (s->rc == 2 && (b > 0 || b < -1)) return 0;
    a = mn(s->c); b = mx(s->c);
    if (s->cc == 0 && a != 0) return 0;
    if (s->cc == 1 && (a < 0 || a > 1)) return 0;
    if (s->cc == 2 && (b > 0 || b < -1)) return 0;
    return 1;
}
/* canonicalise raw s in place; offset (dr,dc) returned */
static void canon(St *s, int *dr, int *dc) {
    *dr = *dc = 0;
    if (s->rc == 1 && mn(s->r) >= 2) s->rc = 0;
    if (s->rc == 2 && mx(s->r) <= -2) s->rc = 0;
    if (s->cc == 1 && mn(s->c) >= 2) s->cc = 0;
    if (s->cc == 2 && mx(s->c) <= -2) s->cc = 0;
    if (s->rc == 0) { *dr = mn(s->r); for (int i = 0; i < 3; i++) s->r[i] -= *dr; }
    if (s->cc == 0) { *dc = mn(s->c); for (int i = 0; i < 3; i++) s->c[i] -= *dc; }
}
static int inside(int r, int c, int rc, int cc) {
    if (rc == 1 && r < 0) return 0; if (rc == 2 && r > 0) return 0;
    if (cc == 1 && c < 0) return 0; if (cc == 2 && c > 0) return 0;
    return 1;
}
/* content code: -1 wall, else bitmask of labels */
static void contents(const St *s, int i, int *cont) {
    for (int d = 0; d < 4; d++) {
        int r = s->r[i] + DR[d], c = s->c[i] + DC[d];
        if (!inside(r, c, s->rc, s->cc)) { cont[d] = -1; continue; }
        int m = 0; for (int j = 0; j < 3; j++) if (j != i && s->r[j] == r && s->c[j] == c) m |= 1 << j;
        cont[d] = m;
    }
}

/* successor structure: up to 5 options, each up to 4 outcomes, each up to 9 alternatives.
   alt value: -2 = X (spread > D), else index; off = translation offset (plane alternative = alt 0) */
typedef struct { int nopt; int nout[5]; int nalt[5][4]; long alt[5][4][9]; int offr[5][4], offc[5][4]; } Succ;

static void successors(long idx, Succ *S) {
    St s; decode(idx, &s);
    int t = s.t, cont[4]; contents(&s, t, cont);
    int stab[8], ns = 0;
    for (int g = 0; g < 8; g++) { int ok = 1; for (int d = 0; d < 4; d++) if (cont[GACT[g][d]] != cont[d]) { ok = 0; break; } if (ok) stab[ns++] = g; }
    S->nopt = 0;
    /* stay */
    { St n = s; n.t = (t + 1) % 3; S->nout[0] = 1; S->nalt[0][0] = 1; S->alt[0][0][0] = encode(&n); S->offr[0][0] = S->offc[0][0] = 0; S->nopt = 1; }
    for (int d = 0; d < 4; d++) {
        if (cont[d] == -1) continue;
        int o = S->nopt++; int seen[4] = {0, 0, 0, 0}; S->nout[o] = 0;
        for (int k = 0; k < ns; k++) {
            int w = GACT[stab[k]][d]; if (seen[w]) continue; seen[w] = 1;
            int u = S->nout[o]++; S->nalt[o][u] = 0;
            St q = s; q.r[t] += DR[w]; q.c[t] += DC[w]; q.t = (t + 1) % 3;
            int rcs[3] = {s.rc, -1, -1}, nr = 1, ccs[3] = {s.cc, -1, -1}, nc = 1;
            if (!PLANE) {
                if (s.rc == 0 && w == 0 && q.r[t] < mn(s.r)) rcs[nr++] = 11;   /* N* */
                if (s.rc == 0 && w == 2 && q.r[t] > mx(s.r)) rcs[nr++] = 12;   /* S* */
                if (s.cc == 0 && w == 3 && q.c[t] < mn(s.c)) ccs[nc++] = 11;   /* W* */
                if (s.cc == 0 && w == 1 && q.c[t] > mx(s.c)) ccs[nc++] = 12;   /* E* */
            }
            for (int a = 0; a < nr; a++) for (int b = 0; b < nc; b++) {
                St x = q; int m;
                if (rcs[a] == 11) { m = mn(x.r); for (int i = 0; i < 3; i++) x.r[i] += 1 - m; x.rc = 1; } else if (rcs[a] == 12) { m = mx(x.r); for (int i = 0; i < 3; i++) x.r[i] += -1 - m; x.rc = 2; } else x.rc = rcs[a];
                if (ccs[b] == 11) { m = mn(x.c); for (int i = 0; i < 3; i++) x.c[i] += 1 - m; x.cc = 1; } else if (ccs[b] == 12) { m = mx(x.c); for (int i = 0; i < 3; i++) x.c[i] += -1 - m; x.cc = 2; } else x.cc = ccs[b];
                int v = S->nalt[o][u]++;
                if (spread(&x) > D) { S->alt[o][u][v] = -2; if (v == 0) { S->offr[o][u] = S->offc[o][u] = 0; } continue; }
                int dr, dc; canon(&x, &dr, &dc);
                long e = encode(&x);
                if (e < 0 || !VALID(e)) { fprintf(stderr, "bad successor\n"); exit(1); }
                S->alt[o][u][v] = e; if (v == 0) { S->offr[o][u] = dr; S->offc[o][u] = dc; }
            }
        }
    }
}

static int md(int r1, int c1, int r2, int c2) { return abs(r1 - r2) + abs(c1 - c2); }
static int isolation(const St *s) {
    int best = 0;
    for (int i = 0; i < 3; i++) { int m = 1 << 30; for (int j = 0; j < 3; j++) if (j != i) { int x = md(s->r[i], s->c[i], s->r[j], s->c[j]); if (x < m) m = x; } if (m > best) best = m; }
    return best;
}

int main(int argc, char **argv) {
    D = atoi(argv[1]); R = atoi(argv[2]); PLANE = 0; ROBUST = 0;
    for (int a = 3; a < argc; a++) { if (!strcmp(argv[a], "plane")) PLANE = 1; if (!strcmp(argv[a], "robust")) ROBUST = 1; }
    V = D + 2; P = V * V; NS = 9L * P * P * P * 3;
    for (int g = 0; g < 8; g++) for (int d = 0; d < 4; d++) GACT[g][d] = dirOf(G[g][0][0] * DR[d] + G[g][0][1] * DC[d], G[g][1][0] * DR[d] + G[g][1][1] * DC[d]);
    validb = calloc(NS / 8 + 1, 1); loseb = calloc(NS / 8 + 1, 1);
    long nvalid = 0;
    for (long i = 0; i < NS; i++) { St s; decode(i, &s); if (PLANE && (s.rc || s.cc)) continue; if (isValid(&s)) { SETV(i); nvalid++; } }
    printf("D %d %s valid states %ld\n", D, PLANE ? "plane" : "walls", nvalid); fflush(stdout);
    Succ S; int changed = 1, sweeps = 0; long nlose = 0;
    while (changed) {
        changed = 0; sweeps++;
        for (long i = 0; i < NS; i++) {
            if (!VALID(i) || LOSE(i)) continue;
            successors(i, &S);
            for (int o = 0; o < S.nopt; o++) {
                int all = 1;
                for (int u = 0; u < S.nout[o] && all; u++) {
                    int any = 0;
                    for (int v = 0; v < S.nalt[o][u]; v++) { long e = S.alt[o][u][v]; if (e == -2 || LOSE(e)) { any = 1; break; } }
                    if (!any) all = 0;
                }
                if (all) { SETL(i); nlose++; changed = 1; break; }
            }
        }
    }
    printf("phase 1 (%d sweeps): controller forces spread > D from %ld states\n", sweeps, nlose);
    long hist[64] = {0}, ctxl[9] = {0}, minIsoSafeFail = 0;
    int maxIsoNotLost = -1;
    long histAll[64] = {0};
    for (long i = 0; i < NS; i++) {
        if (!VALID(i)) continue; St s; decode(i, &s); int iso = isolation(&s);
        histAll[iso]++;
        if (LOSE(i)) { hist[iso]++; ctxl[s.rc * 3 + s.cc]++; }
    }
    (void)minIsoSafeFail; (void)maxIsoNotLost;
    printf("lost states by isolation:"); for (int j = 0; j < 64; j++) if (hist[j]) printf(" %d:%ld", j, hist[j]); printf("\n");
    printf("all states by isolation:"); for (int j = 0; j < 64; j++) if (histAll[j]) printf(" %d:%ld", j, histAll[j]); printf("\n");
    printf("lost by context (rc,cc):"); for (int j = 0; j < 9; j++) printf(" %d%d:%ld", j / 3, j % 3, ctxl[j]); printf("\n");
    fflush(stdout);
    /* phase 2 on F/F non-aligned safe states */
    int A = 2 * R + 1, NA_ = A * A;
    long FFN0 = (long)P * P * P * 3;
    long nff = 0; for (long i = 0; i < FFN0; i++) { if (!VALID(i)) continue; St s; decode(i, &s); if (s.rc == 0 && s.cc == 0 && !LOSE(i) && !aligned(&s)) nff++; }
    long *ff = malloc(sizeof(long) * nff); long m2 = 0;
    for (long i = 0; i < FFN0; i++) { if (!VALID(i)) continue; St s; decode(i, &s); if (s.rc == 0 && s.cc == 0 && !LOSE(i) && !aligned(&s)) ff[m2++] = i; }
    /* map index -> position in ff via a hash: use an int array over NS restricted (F/F block is the first P^3*3 indices) */
    long FFN = (long)P * P * P * 3;
    int *pos = malloc(sizeof(int) * FFN); for (long i = 0; i < FFN; i++) pos[i] = -1;
    for (long j = 0; j < nff; j++) pos[ff[j]] = (int)j;
    unsigned char *W2 = calloc((size_t)nff * NA_, 1);
    changed = 1; sweeps = 0;
    while (changed) {
        changed = 0; sweeps++;
        for (long j = 0; j < nff; j++) {
            successors(ff[j], &S);
            for (int a = -R; a <= R; a++) for (int b = -R; b <= R; b++) {
                long w = j * NA_ + (a + R) * A + (b + R); if (W2[w]) continue;
                for (int o = 0; o < S.nopt; o++) {
                    int ok = 1;
                    for (int u = 0; u < S.nout[o] && ok; u++) {
                        long e = S.alt[o][u][0];
                        if (e == -2 || LOSE(e)) continue;
                        if (ROBUST) { int bad = 0; for (int v = 1; v < S.nalt[o][u]; v++) { long e2 = S.alt[o][u][v]; if (e2 == -2 || LOSE(e2)) bad = 1; } if (bad) continue; }
                        St n; decode(e, &n);
                        if (n.rc || n.cc) { ok = 0; break; }
                        int na = a + S.offr[o][u], nb = b + S.offc[o][u];
                        if (abs(na) > R || abs(nb) > R) continue;   /* strict: checked before alignment */
                        if (aligned(&n)) { ok = 0; break; }
                        int pj = pos[e]; if (pj < 0) { fprintf(stderr, "missing ff\n"); exit(1); }
                        if (!W2[(long)pj * NA_ + (na + R) * A + (nb + R)]) { ok = 0; break; }
                    }
                    if (ok) { W2[w] = 1; changed = 1; break; }
                }
            }
        }
    }
    long lost2 = 0; for (long j = 0; j < nff; j++) if (W2[j * NA_ + R * A + R]) lost2++;
    printf("phase 2 (%d sweeps): non-aligned safe plane states %ld; controller forces drift > %d from %ld\n", sweeps, nff, R, lost2);
    return 0;
}
