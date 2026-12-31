/* Referee's independent implementation of Lemma L3 (confinement), written from the report's statement.
   Quarter plane {r >= 0, c >= 0}.  k = 1 (lone) or 2 (pair) labelled robots, alternating turns, global
   controller (stay or any requested direction), adversary picks the image of the request under any
   symmetry (all 8, or rotations only with 'chir') of the mover's labelled view.  The adversary wants
   every robot to stay within Manhattan distance rho of its home forever.  We compute the adversary's
   SAFE set as a greatest fixed point (removal iteration) and report homes from which some first turn
   is not safe.
   usage: ./myconfine rho M AMAX [lone] [chir]                build: cc -O2 -o myconfine myconfine.c */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int rho, M, AMAX, K = 2, CHIR = 0, NG;
static int MAT[8][2][2];
static const int VEC[4][2] = {{-1,0},{0,1},{1,0},{0,-1}};
static int home[2][2];
static int B;                        /* box side 2 rho + 1 */
static int nballs[2], ball[2][200][2];
static unsigned char *unsafe;
static int find(int i, int r, int c) { for (int q = 0; q < nballs[i]; q++) if (ball[i][q][0] == r && ball[i][q][1] == c) return q; return -1; }
static long sid(int a, int b, int t) { return ((long)a * 200 + b) * 2 + t; }
static int vecidx(int r, int c) { for (int q = 0; q < 4; q++) if (VEC[q][0] == r && VEC[q][1] == c) return q; return -1; }
static int solve(void) {
    for (int i = 0; i < K; i++) {
        nballs[i] = 0;
        for (int a = -rho; a <= rho; a++) for (int b = -rho; b <= rho; b++) {
            int r = home[i][0] + a, c = home[i][1] + b;
            if (abs(a) + abs(b) <= rho && r >= 0 && c >= 0) { ball[i][nballs[i]][0] = r; ball[i][nballs[i]][1] = c; nballs[i]++; }
        }
    }
    int nb = K == 2 ? nballs[1] : 1;
    memset(unsafe, 0, 200L * 200 * 2);
    int ch = 1;
    while (ch) {
        ch = 0;
        for (int a = 0; a < nballs[0]; a++) for (int b = 0; b < nb; b++) for (int t = 0; t < K; t++) {
            long s = sid(a, b, t); if (unsafe[s]) continue;
            int pos[2][2] = {{ball[0][a][0], ball[0][a][1]}, {0, 0}};
            if (K == 2) { pos[1][0] = ball[1][b][0]; pos[1][1] = ball[1][b][1]; }
            int view[4];
            for (int d = 0; d < 4; d++) {
                int r = pos[t][0] + VEC[d][0], c = pos[t][1] + VEC[d][1];
                if (r < 0 || c < 0) view[d] = 9;
                else view[d] = (K == 2 && pos[1-t][0] == r && pos[1-t][1] == c) ? 1 : 0;
            }
            int syms[8], ns = 0;
            for (int g = 0; g < NG; g++) {
                int ok = 1;
                for (int d = 0; d < 4 && ok; d++) {
                    int e = vecidx(MAT[g][0][0]*VEC[d][0] + MAT[g][0][1]*VEC[d][1], MAT[g][1][0]*VEC[d][0] + MAT[g][1][1]*VEC[d][1]);
                    if (view[e] != view[d]) ok = 0;
                }
                if (ok) syms[ns++] = g;
            }
            int nt = (t + 1) % K;
            int ctrlwins = unsafe[sid(a, b, nt)];          /* stay */
            for (int d = 0; d < 4 && !ctrlwins; d++) {
                if (view[d] == 9) continue;
                int advok = 0;
                for (int k = 0; k < ns && !advok; k++) {
                    int g = syms[k];
                    int vr = MAT[g][0][0]*VEC[d][0] + MAT[g][0][1]*VEC[d][1], vc = MAT[g][1][0]*VEC[d][0] + MAT[g][1][1]*VEC[d][1];
                    int r = pos[t][0] + vr, c = pos[t][1] + vc;
                    int q = find(t, r, c); if (q < 0) continue;     /* leaves the ball: not an option for the adversary */
                    int na = a, nbb = b; if (t == 0) na = q; else nbb = q;
                    if (!unsafe[sid(na, nbb, nt)]) advok = 1;
                }
                if (!advok) ctrlwins = 1;
            }
            if (ctrlwins) { unsafe[s] = 1; ch = 1; }
        }
    }
    int a0 = find(0, home[0][0], home[0][1]), b0 = K == 2 ? find(1, home[1][0], home[1][1]) : 0;
    for (int t = 0; t < K; t++) if (unsafe[sid(a0, b0, t)]) return 1;
    return 0;
}
int main(int argc, char **argv) {
    rho = atoi(argv[1]); M = atoi(argv[2]); AMAX = atoi(argv[3]);
    for (int i = 4; i < argc; i++) { if (!strcmp(argv[i], "lone")) K = 1; if (!strcmp(argv[i], "chir")) CHIR = 1; }
    NG = 0;
    for (int sw = 0; sw < 2; sw++) for (int s1 = -1; s1 <= 1; s1 += 2) for (int s2 = -1; s2 <= 1; s2 += 2) {
        int Mx[2][2] = {{0,0},{0,0}};
        if (!sw) { Mx[0][0] = s1; Mx[1][1] = s2; } else { Mx[0][1] = s1; Mx[1][0] = s2; }
        if (CHIR && Mx[0][0]*Mx[1][1] - Mx[0][1]*Mx[1][0] != 1) continue;
        memcpy(MAT[NG++], Mx, sizeof Mx);
    }
    unsafe = malloc(200L * 200 * 2);
    long n = 0, lost = 0; int maxd = -1;
    for (int a1 = 0; a1 <= AMAX; a1++) for (int a2 = 0; a2 <= AMAX; a2++) {
        home[0][0] = a1; home[0][1] = a2;
        if (K == 1) { n++; if (solve()) { lost++; if (lost <= 5) printf("lost lone home (%d,%d)\n", a1, a2); } continue; }
        for (int d1 = -M; d1 <= M; d1++) for (int d2 = -M; d2 <= M; d2++) {
            if (abs(d1) + abs(d2) > M || a1 + d1 < 0 || a2 + d2 < 0) continue;
            home[1][0] = a1 + d1; home[1][1] = a2 + d2; n++;
            if (solve()) { lost++; if (abs(d1)+abs(d2) > maxd) maxd = abs(d1)+abs(d2); if (lost <= 3) printf("lost homes (%d,%d) (%d,%d)\n", a1, a2, a1+d1, a2+d2); }
        }
    }
    printf("myconfine rho %d M %d AMAX %d %s%s: instances %ld lost %ld (max home distance among lost %d)\n", rho, M, AMAX, K == 1 ? "lone" : "pair", CHIR ? " chir" : "", n, lost, maxd);
    return 0;
}
