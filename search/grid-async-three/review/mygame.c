/* Referee's independent implementation of the local games L1 (spread) and L2 (drift).
   Written from the specification in proof/grid-async-three-impossible.md, Sections 3 and 4.2,
   without reusing wallgame.c.  Differences of implementation:
     - the 'high' wall contexts (S, E) are stored mirrored (distance to the wall), so every
       non-F axis is stored as non-negative distances 0..D+1 from the boundary line;
     - views are built as explicit 4-slot arrays and symmetries as signed permutation matrices,
       applied to the requested vector (not via a precomputed action table);
     - phase 1 computes the adversary's SAFE set as a greatest fixed point (iterate removals);
     - phase 2 is stricter than the report: an outcome whose anchor offset leaves [-R,R]^2 is
       bad for the adversary even if the outcome is aligned ('strict'), unless 'lax' is given.
   usage: ./mygame D R [plane] [robust] [lax] [chir]   (chir: rotations only = common chirality)
   build: cc -O2 -o mygame mygame.c                                                          */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int D, R, PLANE = 0, ROBUST = 0, LAX = 0, CHIR = 0;
static int V; static long V6;
static unsigned char *valid, *bad;   /* bitsets: valid state; not safe (controller wins) */
#define GET(b,i) (((b)[(i)>>3]>>((i)&7))&1)
#define SET(b,i) ((b)[(i)>>3] |= (unsigned char)(1u<<((i)&7)))
static const int VEC[4][2] = {{-1,0},{0,1},{1,0},{0,-1}};
static int MAT[8][2][2]; static int NG;
typedef struct { int ctx[2]; int t; int p[3][2]; } S;   /* p actual coordinates; ctx[0] rows, ctx[1] cols: 0 F, 1 LO, 2 HI */
static long enc(const S *s) {
    long x = (s->ctx[0] * 3 + s->ctx[1]) * 3 + s->t;
    for (int i = 0; i < 3; i++) for (int a = 0; a < 2; a++) {
        int v = s->p[i][a]; if (s->ctx[a] == 2) v = -v;
        if (v < 0 || v >= V) return -1;
        x = x * V + v;
    }
    return x;
}
static void dec(long x, S *s) {
    for (int i = 2; i >= 0; i--) for (int a = 1; a >= 0; a--) { s->p[i][a] = x % V; x /= V; }
    s->t = x % 3; x /= 3; s->ctx[1] = x % 3; s->ctx[0] = x / 3;
    for (int i = 0; i < 3; i++) for (int a = 0; a < 2; a++) if (s->ctx[a] == 2) s->p[i][a] = -s->p[i][a];
}
static int lo(const S *s, int a) { int m = s->p[0][a]; for (int i = 1; i < 3; i++) if (s->p[i][a] < m) m = s->p[i][a]; return m; }
static int hi(const S *s, int a) { int m = s->p[0][a]; for (int i = 1; i < 3; i++) if (s->p[i][a] > m) m = s->p[i][a]; return m; }
static int spr(const S *s) { int x = hi(s,0)-lo(s,0), y = hi(s,1)-lo(s,1); return x > y ? x : y; }
static int isvalid(const S *s) {
    if (spr(s) > D) return 0;
    for (int a = 0; a < 2; a++) {
        if (s->ctx[a] == 0 && lo(s,a) != 0) return 0;
        if (s->ctx[a] == 1 && !(lo(s,a) >= 0 && lo(s,a) <= 1)) return 0;
        if (s->ctx[a] == 2 && !(hi(s,a) <= 0 && hi(s,a) >= -1)) return 0;
    }
    return 1;
}
static int exists(const S *s, int r, int c) {
    int q[2] = {r, c};
    for (int a = 0; a < 2; a++) { if (s->ctx[a] == 1 && q[a] < 0) return 0; if (s->ctx[a] == 2 && q[a] > 0) return 0; }
    return 1;
}
/* normalise: leave wall contexts whose robots are all >= 2 away; translate F axes; returns offsets */
static void norm(S *s, int off[2]) {
    for (int a = 0; a < 2; a++) {
        if (s->ctx[a] == 1 && lo(s,a) >= 2) s->ctx[a] = 0;
        if (s->ctx[a] == 2 && hi(s,a) <= -2) s->ctx[a] = 0;
        off[a] = 0;
        if (s->ctx[a] == 0) { off[a] = lo(s,a); for (int i = 0; i < 3; i++) s->p[i][a] -= off[a]; }
    }
}
/* outcome list: for controller option o (0 stay, 1..4 directions), outcome u, alternatives */
typedef struct { long st; int off[2]; } Alt;   /* st = -2: spread exceeded */
typedef struct { int nout; int nalt[4]; Alt alt[4][4]; } Opt;
static int gen(long x, Opt *opt) {
    S s; dec(x, &s); int t = s.t, n = 0;
    int view[4];
    for (int d = 0; d < 4; d++) {
        int r = s.p[t][0] + VEC[d][0], c = s.p[t][1] + VEC[d][1];
        if (!exists(&s, r, c)) { view[d] = 16; continue; }
        int m = 0; for (int j = 0; j < 3; j++) if (j != t && s.p[j][0] == r && s.p[j][1] == c) m |= 1 << j;
        view[d] = m;
    }
    int sym[8], nsym = 0;
    for (int g = 0; g < NG; g++) {
        int ok = 1;
        for (int d = 0; d < 4 && ok; d++) {
            int vr = MAT[g][0][0]*VEC[d][0] + MAT[g][0][1]*VEC[d][1], vc = MAT[g][1][0]*VEC[d][0] + MAT[g][1][1]*VEC[d][1];
            int e = -1; for (int k = 0; k < 4; k++) if (VEC[k][0] == vr && VEC[k][1] == vc) e = k;
            if (view[e] != view[d]) ok = 0;
        }
        if (ok) sym[nsym++] = g;
    }
    /* stay */
    { S y = s; y.t = (t+1)%3; int off[2]; norm(&y, off); opt[n].nout = 1; opt[n].nalt[0] = 1; opt[n].alt[0][0].st = enc(&y); opt[n].alt[0][0].off[0] = off[0]; opt[n].alt[0][0].off[1] = off[1]; n++; }
    for (int d = 0; d < 4; d++) {
        if (view[d] == 16) continue;
        int got[4] = {0,0,0,0}; opt[n].nout = 0;
        for (int k = 0; k < nsym; k++) {
            int g = sym[k];
            int vr = MAT[g][0][0]*VEC[d][0] + MAT[g][0][1]*VEC[d][1], vc = MAT[g][1][0]*VEC[d][0] + MAT[g][1][1]*VEC[d][1];
            int e = -1; for (int q = 0; q < 4; q++) if (VEC[q][0] == vr && VEC[q][1] == vc) e = q;
            if (got[e]) continue; got[e] = 1;
            int u = opt[n].nout++; opt[n].nalt[u] = 0;
            S y = s; y.p[t][0] += vr; y.p[t][1] += vc; y.t = (t+1)%3;
            /* wall alternatives per axis: 0 = keep context; 1 = summon low wall; 2 = summon high wall */
            int ch[2][2], nch[2];
            for (int a = 0; a < 2; a++) {
                nch[a] = 1; ch[a][0] = -1;
                if (!PLANE && s.ctx[a] == 0) {
                    if (y.p[t][a] < lo(&s, a)) ch[a][nch[a]++] = 1;
                    if (y.p[t][a] > hi(&s, a)) ch[a][nch[a]++] = 2;
                }
            }
            for (int i0 = 0; i0 < nch[0]; i0++) for (int i1 = 0; i1 < nch[1]; i1++) {
                S z = y; int pick[2] = {ch[0][i0], ch[1][i1]};
                for (int a = 0; a < 2; a++) {
                    if (pick[a] == 1) { int m = lo(&z, a); for (int i = 0; i < 3; i++) z.p[i][a] += 1 - m; z.ctx[a] = 1; }
                    if (pick[a] == 2) { int m = hi(&z, a); for (int i = 0; i < 3; i++) z.p[i][a] += -1 - m; z.ctx[a] = 2; }
                }
                Alt *A = &opt[n].alt[u][opt[n].nalt[u]++];
                if (spr(&z) > D) { A->st = -2; A->off[0] = A->off[1] = 0; continue; }
                norm(&z, A->off);
                A->st = enc(&z);
                if (A->st < 0 || !GET(valid, A->st)) { fprintf(stderr, "invalid successor\n"); exit(2); }
            }
        }
        n++;
    }
    return n;
}
static int isol(const S *s) {
    int best = 0;
    for (int i = 0; i < 3; i++) { int m = 1<<30; for (int j = 0; j < 3; j++) if (j != i) { int d = abs(s->p[i][0]-s->p[j][0]) + abs(s->p[i][1]-s->p[j][1]); if (d < m) m = d; } if (m > best) best = m; }
    return best;
}
static int algn(const S *s) { return (s->p[0][0]==s->p[1][0] && s->p[1][0]==s->p[2][0]) || (s->p[0][1]==s->p[1][1] && s->p[1][1]==s->p[2][1]); }
int main(int argc, char **argv) {
    D = atoi(argv[1]); R = atoi(argv[2]);
    for (int i = 3; i < argc; i++) { if (!strcmp(argv[i],"plane")) PLANE=1; if (!strcmp(argv[i],"robust")) ROBUST=1; if (!strcmp(argv[i],"lax")) LAX=1; if (!strcmp(argv[i],"chir")) CHIR=1; }
    /* group: all signed permutation matrices (8), or the 4 rotations */
    NG = 0;
    for (int sw = 0; sw < 2; sw++) for (int s1 = -1; s1 <= 1; s1 += 2) for (int s2 = -1; s2 <= 1; s2 += 2) {
        int M[2][2] = {{0,0},{0,0}};
        if (!sw) { M[0][0] = s1; M[1][1] = s2; } else { M[0][1] = s1; M[1][0] = s2; }
        int det = M[0][0]*M[1][1] - M[0][1]*M[1][0];
        if (CHIR && det != 1) continue;
        memcpy(MAT[NG++], M, sizeof M);
    }
    V = D + 2; V6 = 1; for (int i = 0; i < 6; i++) V6 *= V;
    long N = 27 * V6;
    valid = calloc(N/8+1, 1); bad = calloc(N/8+1, 1);
    long nv = 0;
    for (long x = 0; x < N; x++) { S s; dec(x, &s); if (PLANE && (s.ctx[0] || s.ctx[1])) continue; if (isvalid(&s)) { SET(valid, x); nv++; } }
    printf("mygame D %d %s%s: valid states %ld\n", D, PLANE ? "plane" : "walls", CHIR ? " (rotations only)" : "", nv); fflush(stdout);
    Opt opt[5]; long nbad = 0; int ch = 1, sw = 0;
    while (ch) {
        ch = 0; sw++;
        for (long x = 0; x < N; x++) {
            if (!GET(valid, x) || GET(bad, x)) continue;
            int n = gen(x, opt), ctrl = 0;
            for (int o = 0; o < n && !ctrl; o++) {
                int allbad = 1;
                for (int u = 0; u < opt[o].nout && allbad; u++) {
                    int ub = 0;
                    for (int v = 0; v < opt[o].nalt[u]; v++) { long y = opt[o].alt[u][v].st; if (y == -2 || GET(bad, y)) ub = 1; }
                    if (!ub) allbad = 0;
                }
                if (allbad) ctrl = 1;
            }
            if (ctrl) { SET(bad, x); nbad++; ch = 1; }
        }
    }
    long h[64] = {0}, ctx[9] = {0};
    for (long x = 0; x < N; x++) if (GET(bad, x)) { S s; dec(x, &s); h[isol(&s)]++; ctx[s.ctx[0]*3+s.ctx[1]]++; }
    printf("phase 1 (%d sweeps): lost %ld\nlost by isolation:", sw, nbad);
    for (int i = 0; i < 64; i++) if (h[i]) printf(" %d:%ld", i, h[i]);
    printf("\nlost by context:"); for (int i = 0; i < 9; i++) printf(" %d%d:%ld", i/3, i%3, ctx[i]); printf("\n"); fflush(stdout);
    if (R < 0) return 0;
    /* phase 2: F/F block is ctx index 0, i.e. x < 3*V6 */
    long NF = 3 * V6; int A = 2*R+1, NA = A*A;
    int *pos = malloc(sizeof(int) * NF); long nff = 0;
    for (long x = 0; x < NF; x++) { pos[x] = -1; if (!GET(valid, x) || GET(bad, x)) continue; S s; dec(x, &s); if (algn(&s)) continue; pos[x] = (int)nff++; }
    long *lst = malloc(sizeof(long) * nff); for (long x = 0; x < NF; x++) if (pos[x] >= 0) lst[pos[x]] = x;
    unsigned char *lostw = calloc((size_t)nff * NA, 1);   /* 1 = adversary cannot guarantee */
    ch = 1; sw = 0;
    while (ch) {
        ch = 0; sw++;
        for (long j = 0; j < nff; j++) {
            int n = gen(lst[j], opt);
            for (int a = -R; a <= R; a++) for (int b = -R; b <= R; b++) {
                long w = j*NA + (a+R)*A + (b+R); if (lostw[w]) continue;
                int ctrl = 0;
                for (int o = 0; o < n && !ctrl; o++) {
                    int advok = 0;
                    for (int u = 0; u < opt[o].nout && !advok; u++) {
                        Alt *P = &opt[o].alt[u][0];   /* plane alternative is always the first */
                        if (P->st == -2 || GET(bad, P->st)) continue;
                        if (ROBUST) { int bb = 0; for (int v = 1; v < opt[o].nalt[u]; v++) { long y = opt[o].alt[u][v].st; if (y == -2 || GET(bad, y)) bb = 1; } if (bb) continue; }
                        int na = a + P->off[0], nb = b + P->off[1];
                        S y; dec(P->st, &y);
                        if (algn(&y)) { if (LAX || (abs(na) <= R && abs(nb) <= R)) advok = 1; continue; }
                        if (abs(na) > R || abs(nb) > R) continue;
                        if (!lostw[(long)pos[P->st]*NA + (na+R)*A + (nb+R)]) advok = 1;
                    }
                    if (!advok) ctrl = 1;
                }
                if (ctrl) { lostw[w] = 1; ch = 1; }
            }
        }
    }
    long l2 = 0; for (long j = 0; j < nff; j++) if (lostw[j*NA + R*A + R]) l2++;
    printf("phase 2 (%d sweeps, %s%s): safe non-aligned plane states %ld; adversary fails to keep anchor within %d from %ld\n", sw, LAX ? "lax" : "strict", ROBUST ? ", robust" : "", nff, R, l2);
    return 0;
}
