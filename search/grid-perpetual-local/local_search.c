/* Part 1 (c): bounded search for a two-robot, two-colour table (FSYNC, phi = 1, chirality, R1:
   stay at the symmetric views) that explores every grid of a list from EVERY placement
   (translation) of one fixed local pattern: colour 0 on (r,c), colour 1 on (r,c+1).
   (A locally-defined Init in the sense of [Bramas2023Chirality] §2.7.  By the quarter- and
   half-turn symmetry of the grid family, the other orientations of the pattern are equivalent.)
   Views/actions exactly as theorem3_thin.c.  Lazy DFS; a placement succeeds when its run reaches a
   covering cycle or a configuration already proved good on this branch.  EXCL=1: towers and
   edge swaps kill the branch.  RUN=broad|column|free fixes the open pair views (default broad).
   argv: time limit (s), then grid list "m,n;m,n;..." */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#define NV 60
#define MAXG 400
static int act[NV], nopt[NV], nmv[NV], fixedv[NV];
static int DR[4] = {-1, 0, 1, 0}, DC[4] = {0, 1, 0, -1};
static long long nodes = 0; static double tlimit; static clock_t t0; static int timeout = 0;
static int excl = 1, maxv = 1000, nassigned = 0;
static int vid(int wt, int rel, int own, int oc) { return ((wt * 5 + rel) * 2 + own) * 2 + oc; }
typedef struct { int r[2], c[2], col[2]; } Conf;
typedef struct { int m, n, M; int *vis; char *ok; int *traj; int len; int np; Conf *pl; } Grid;
static Grid G[MAXG]; static int NG; static int gm, gn;
static int *undo; static int undolen = 0; static int *undog;
static int inside(int r, int c) { return r >= 0 && r < gm && c >= 0 && c < gn; }
static int keyof(Grid *g, Conf *x) {
  int a = ((x->r[0] * g->n + x->c[0]) * 2 + x->col[0]);
  int b = ((x->r[1] * g->n + x->c[1]) * 2 + x->col[1]);
  if (a > b) { int t = a; a = b; b = t; }
  return a * g->M + b;
}
static void view(Conf *x, int i, int *v, int *anchor) {
  int r = x->r[i], c = x->c[i], j = 1 - i, walls[4], nw = 0, d;
  for (d = 0; d < 4; d++) { walls[d] = !inside(r + DR[d], c + DC[d]); nw += walls[d]; }
  int tower = (x->r[j] == r && x->c[j] == c), od = -1;
  for (d = 0; d < 4; d++) if (x->r[j] == r + DR[d] && x->c[j] == c + DC[d]) od = d;
  int own = x->col[i], oc = x->col[j];
  if (nw == 0) {
    if (tower) { *v = vid(0, 1, own, oc); *anchor = 0; }
    else if (od < 0) { *v = vid(0, 0, own, 0); *anchor = 0; }
    else { *v = vid(0, 2, own, oc); *anchor = od; }
  } else if (nw == 1) {
    int w = 0; for (d = 0; d < 4; d++) if (walls[d]) w = d;
    *anchor = w;
    if (tower) *v = vid(1, 1, own, oc);
    else if (od < 0) *v = vid(1, 0, own, 0);
    else *v = vid(1, od == (w + 2) % 4 ? 2 : od == (w + 3) % 4 ? 3 : 4, own, oc);
  } else {
    int w = 0; for (d = 0; d < 4; d++) if (walls[d] && walls[(d + 1) % 4]) w = d;
    *anchor = w;
    if (tower) *v = vid(2, 1, own, oc);
    else if (od < 0) *v = vid(2, 0, own, 0);
    else *v = vid(2, od == (w + 2) % 4 ? 2 : 3, own, oc);
  }
}
static int wdir(int v, int anchor, int mv) {
  int wt = v / 20, rel = (v / 4) % 5;
  if (mv == 0) return -1;
  if (wt == 0) { if (rel < 2) return -1; return (anchor + mv - 1) % 4; }
  if (wt == 1) return (anchor + mv) % 4;
  return (anchor + mv + 1) % 4;
}
static int stampv = 0, covstamp[8192];
static int deepest = -1, deepestp = -1;
static void report(void) {
  printf("FOUND. Table (views met):\n");
  for (int v = 0; v < NV; v++) if (act[v] >= 0)
    printf("  {%d,%d,%d,%d, %d,%d},\n", v / 20, (v / 4) % 5, (v / 2) % 2, v % 2, act[v] / 8, act[v] % 8);
  printf("FIXSTR ");
  for (int v = 0; v < NV; v++) if (act[v] >= 0)
    printf("%d,%d,%d,%d,%d,%d;", v / 20, (v / 4) % 5, (v / 2) % 2, v % 2, act[v] / 8, act[v] % 8);
  printf("\n");
  fflush(stdout);
}
static int place(int gi, int pi);
static int sim(int gi, int pi, int pbase, Conf x) {
  nodes++;
  if ((nodes & 0xfff) == 0 && (double)(clock() - t0) / CLOCKS_PER_SEC > tlimit) { timeout = 1; return 0; }
  Grid *g = &G[gi]; gm = g->m; gn = g->n;
  int base = g->len, res = 0;
  for (;;) {
    int k = keyof(g, &x), tv = g->vis[k];
    int done = g->ok[k];
    if (!done && tv >= pbase && tv < g->len && g->traj[tv] == k) {
      stampv++; int cnt = 0;
      for (int t = tv; t < g->len; t++) {
        int kk = g->traj[t], a = (kk / g->M) / 2, b = (kk % g->M) / 2;
        if (covstamp[a] != stampv) { covstamp[a] = stampv; cnt++; }
        if (covstamp[b] != stampv) { covstamp[b] = stampv; cnt++; }
      }
      if (cnt != g->m * g->n) break;
      done = 1;
    }
    if (done) {
      int u0 = undolen;
      for (int t = pbase; t < g->len; t++) { g->ok[g->traj[t]] = 1; undo[undolen] = g->traj[t]; undog[undolen++] = gi; }
      res = place(gi, pi + 1);
      while (undolen > u0) { undolen--; G[undog[undolen]].ok[undo[undolen]] = 0; }
      gm = g->m; gn = g->n;
      break;
    }
    int v[2], an[2], i;
    view(&x, 0, &v[0], &an[0]); view(&x, 1, &v[1], &an[1]);
    for (i = 0; i < 2; i++) if (act[v[i]] < 0) break;
    if (i < 2) {
      int vv = v[i], o, nm = nmv[vv];
      if (nassigned >= maxv) break;
      nassigned++;
      for (o = 0; o < nopt[vv] && res == 0 && !timeout; o++) {
        act[vv] = (o / nm) * 8 + o % nm;
        res = sim(gi, pi, pbase, x);
        gm = g->m; gn = g->n;
      }
      act[vv] = -1; nassigned--;
      break;
    }
    g->vis[k] = g->len; g->traj[g->len++] = k;
    Conf y = x;
    for (i = 0; i < 2; i++) {
      int a = act[v[i]]; y.col[i] = a / 8;
      int d = wdir(v[i], an[i], a % 8);
      if (d >= 0) { int nr = x.r[i] + DR[d], nc = x.c[i] + DC[d]; if (inside(nr, nc)) { y.r[i] = nr; y.c[i] = nc; } }
    }
    if (excl && ((y.r[0] == y.r[1] && y.c[0] == y.c[1]) ||
                 (y.r[0] == x.r[1] && y.c[0] == x.c[1] && y.r[1] == x.r[0] && y.c[1] == x.c[0]))) break;
    x = y;
  }
  g->len = base;
  return res;
}
static int place(int gi, int pi) {
  if (gi == NG) { report(); return 1; }
  Grid *g = &G[gi];
  if (pi == g->np) {
    if (gi + 1 > deepest) { deepest = gi + 1; fprintf(stderr, "grids done %d (last %d x %d) %.1fs nodes %lld\n", deepest, g->m, g->n, (double)(clock() - t0) / CLOCKS_PER_SEC, nodes); }
    G[gi + 1].len = 0;
    return place(gi + 1, 0);
  }
  return sim(gi, pi, g->len, g->pl[pi]);
}
int main(int argc, char **argv) {
  tlimit = argc > 1 ? atof(argv[1]) : 60;
  if (getenv("EXCL")) excl = atoi(getenv("EXCL"));
  if (getenv("MAXV")) maxv = atoi(getenv("MAXV"));
  for (int v = 0; v < NV; v++) {
    int wt = v / 20, rel = (v / 4) % 5;
    nmv[v] = wt == 0 ? (rel < 2 ? 1 : 5) : wt == 1 ? 4 : 3;
    nopt[v] = 2 * nmv[v]; act[v] = -1;
  }
  const char *run = getenv("RUN") ? getenv("RUN") : "broad";
  if (!strcmp(run, "broad")) { act[vid(0, 2, 0, 1)] = 0 * 8 + 2; act[vid(0, 2, 1, 0)] = 1 * 8 + 4; }
  else if (!strcmp(run, "column")) { act[vid(0, 2, 0, 1)] = 0 * 8 + 1; act[vid(0, 2, 1, 0)] = 1 * 8 + 3; }
  /* extra fixed entries: FIX="wt,rel,own,oc,col,mv;..." */
  if (getenv("FIX")) { const char *p = getenv("FIX"); int a, b, c, d, e, f, k;
    while (sscanf(p, "%d,%d,%d,%d,%d,%d%n", &a, &b, &c, &d, &e, &f, &k) == 6) { act[vid(a, b, c, d)] = e * 8 + f; p += k; if (*p == ';') p++; else break; } }
  const char *p = argc > 2 ? argv[2] : "6,6";
  NG = 0; int maxM = 0;
  while (*p) { int m, n, k; if (sscanf(p, "%d,%d%n", &m, &n, &k) != 2) break; p += k; if (*p == ';') p++;
    Grid *g = &G[NG]; g->m = m; g->n = n; g->M = 2 * m * n; if (g->M > maxM) maxM = g->M;
    g->vis = malloc(sizeof(int) * g->M * g->M); memset(g->vis, 0xff, sizeof(int) * g->M * g->M);
    g->ok = calloc(g->M * g->M, 1);
    g->traj = malloc(sizeof(int) * (g->M * g->M + 1)); g->len = 0;
    g->pl = malloc(sizeof(Conf) * m * n); g->np = 0;
    /* placements, the most central first */
    for (int dist = 0; dist <= m + n; dist++)
      for (int r = 0; r < m; r++) for (int c = 0; c + 1 < n; c++) {
        int dr = abs(2 * r - (m - 1)), dc = abs(2 * c + 1 - (n - 1));
        if ((dr > dc ? dr : dc) / 2 != dist && !(dist == 0 && (dr > dc ? dr : dc) / 2 == 0)) continue;
        if ((dr > dc ? dr : dc) / 2 != dist) continue;
        Conf x = {{r, r}, {c, c + 1}, {0, 1}}; g->pl[g->np++] = x; }
    NG++; }
  long tot = 0; for (int i = 0; i < NG; i++) tot += (long)G[i].M * G[i].M;
  undo = malloc(sizeof(int) * tot); undog = malloc(sizeof(int) * tot);
  t0 = clock();
  int res = place(0, 0);
  printf("run %s excl %d maxv %d grids %d: %s; dfs nodes %lld; grids completed on the deepest branch %d; %.1fs\n",
         run, excl, maxv, NG, timeout ? "TIME LIMIT" : res ? "FOUND" : "EXHAUSTED, none", nodes, deepest,
         (double)(clock() - t0) / CLOCKS_PER_SEC);
  return 0;
}
