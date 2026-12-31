/* Theorem 3 of [Bramas2023Chirality], thin grids: search for a COMPLETION of the 13-view broad-run
   table of theorem3_search_report.md (two robots, two colours, FSYNC, phi = 1, chirality, towers
   allowed, model assemblePerpChirality) that explores every m x n grid with a side in 2..5,
   with a designated start PER GRID.

   Views and action codes exactly as in theorem3_search.c:
     wt  : 0 open, 1 side (frame: up = wall, right = clockwise), 2 corner
     rel : 0 alone, 1 tower, 2.. other robot: open 2 = at p; side 2 down, 3 left, 4 right;
           corner 2 cw neighbour, 3 ccw neighbour
     action colour*8 + move; open-nbr 0 stay, 1..4 = p, p+1, p+2, p+3; side 0 stay, 1 right,
     2 down, 3 left; corner 0 stay, 1 cw, 2 ccw; symmetric views (open free, open tower): stay
     (restriction R1, so every execution is deterministic and the scheduler never chooses).
   Sides >= 2: no node has two opposite walls, so these 42 views are all the views of every
   admitted grid; thin grids meet the same views, in other combinations.

   Search: grids in a fixed order; for grid g, try every start in which one robot is on the corner
   (0,0) (complete: an exploring cycle visits (0,0), and a cycle is reached from each of its
   configurations); simulate; when a view without an action is met, branch over its actions
   (lazy DFS); when the lasso closes and its cycle covers the grid, go on to the next grid with
   the extended table; backtrack otherwise.
   FIXED=1 (default): the 13 views of the broad-run table are fixed.  FIXED=0: only the broad run
   (2 open views) is fixed.  Time limit argv[1] seconds; grid list: argv[2] = max side n (24),
   argv[3] = max thin side (5). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define NV 60
#define MAXG 200
static int act[NV], nopt[NV], nmv[NV];
static int DR[4] = {-1, 0, 1, 0}, DC[4] = {0, 1, 0, -1};
static long long nodes = 0, sims = 0;
static double tlimit; static clock_t t0;
static int timeout = 0;
static int nassigned = 0, maxv = 1000, excl = 0;

static int vid(int wt, int rel, int own, int oc) { return ((wt * 5 + rel) * 2 + own) * 2 + oc; }
typedef struct { int r[2], c[2], col[2]; } Conf;
typedef struct { int m, n, M; int *traj; int *vis; int len; int bestdepth; } Grid;
static Grid G[MAXG]; static int NG;
static int gm, gn;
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
    if (nw != 2) { fprintf(stderr, "bad grid\n"); exit(1); }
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
static int stampv = 0, covstamp[4096];
static int covers(Grid *g, int from) {
  int cnt = 0, t; stampv++;
  for (t = from; t < g->len; t++) {
    int k = g->traj[t], a = (k / g->M) / 2, b = (k % g->M) / 2;
    if (covstamp[a] != stampv) { covstamp[a] = stampv; cnt++; }
    if (covstamp[b] != stampv) { covstamp[b] = stampv; cnt++; }
  }
  return cnt == g->m * g->n;
}
static int startidx[MAXG]; static Conf startconf[MAXG];
static int deepest = -1;
static void report(void) {
  printf("FOUND completion. Table:\n");
  for (int v = 0; v < NV; v++) if (act[v] >= 0)
    printf("  view wt=%d rel=%d own=%d oc=%d -> colour %d move %d\n", v / 20, (v / 4) % 5,
           (v / 2) % 2, v % 2, act[v] / 8, act[v] % 8);
  printf("Starts:\n");
  for (int g = 0; g < NG; g++) {
    Conf *x = &startconf[g];
    printf("  %d x %d: (%d,%d) col %d, (%d,%d) col %d\n", G[g].m, G[g].n, x->r[0], x->c[0], x->col[0], x->r[1], x->c[1], x->col[1]);
  }
  fflush(stdout);
}
static int solve(int gi);
/* continue the simulation of grid gi from x */
static int sim(int gi, Conf x) {
  nodes++;
  if ((nodes & 0xfff) == 0 && (double)(clock() - t0) / CLOCKS_PER_SEC > tlimit) { timeout = 1; return -1; }
  Grid *g = &G[gi]; gm = g->m; gn = g->n;
  int base = g->len, res = 0;
  for (;;) {
    int k = keyof(g, &x), tv = g->vis[k];
    if (tv >= 0 && tv < g->len && g->traj[tv] == k) {
      if (covers(g, tv)) res = solve(gi + 1); else res = 0;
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
      for (o = 0; o < nopt[vv] && res == 0; o++) {
        act[vv] = (o / nm) * 8 + o % nm;
        res = sim(gi, x);
        gm = g->m; gn = g->n;
      }
      act[vv] = -1; nassigned--;
      break;
    }
    g->vis[k] = g->len; g->traj[g->len++] = k; sims++;
    Conf y = x;
    for (i = 0; i < 2; i++) {
      int a = act[v[i]]; y.col[i] = a / 8;
      int d = wdir(v[i], an[i], a % 8);
      if (d >= 0) { int nr = x.r[i] + DR[d], nc = x.c[i] + DC[d]; if (inside(nr, nc)) { y.r[i] = nr; y.c[i] = nc; } }
    }
    if (excl && ((y.r[0] == y.r[1] && y.c[0] == y.c[1]) ||
                 (y.r[0] == x.r[1] && y.c[0] == x.c[1] && y.r[1] == x.r[0] && y.c[1] == x.c[0]))) { res = 0; break; }
    x = y;
  }
  g->len = base;
  return res;
}
static int solve(int gi) {
  if (gi > deepest) {
    deepest = gi;
    fprintf(stderr, "reached grid %d (%d x %d) at %.1fs, nodes %lld\n", gi, gi < NG ? G[gi].m : 0, gi < NG ? G[gi].n : 0,
            (double)(clock() - t0) / CLOCKS_PER_SEC, nodes);
  }
  if (gi == NG) { report(); return 1; }
  Grid *g = &G[gi];
  int m = g->m, n = g->n, res = 0;
  if (m >= 6 && n >= 6) {   /* large grid: preferred start, then the broad run through a central node (E and N) */
    Conf L[16]; int nl = 0;
    Conf pref0 = {{0, 0}, {0, 3}, {1, 0}}; L[nl++] = pref0;
    for (int a = 0; a < m; a++) if (abs(2 * a - (m - 1)) <= 1) {
      Conf x = {{a, a - 1}, {n / 2, n / 2}, {0, 1}}; L[nl++] = x;
      Conf y = {{a + 1, a}, {n / 2, n / 2}, {0, 1}}; L[nl++] = y; }
    for (int a = 0; a < n; a++) if (abs(2 * a - (n - 1)) <= 1) {
      Conf x = {{m / 2, m / 2}, {a, a + 1}, {0, 1}}; L[nl++] = x;   /* robot 1 east of robot 0: heading north */
      Conf y = {{m / 2, m / 2}, {a - 1, a}, {0, 1}}; L[nl++] = y; }
    for (int i = 0; i < nl && !res; i++) {
      if (L[i].r[0] < 0 || L[i].r[1] < 0 || L[i].c[0] < 0 || L[i].c[1] < 0 || L[i].r[0] >= m || L[i].r[1] >= m || L[i].c[0] >= n || L[i].c[1] >= n) continue;
      startconf[gi] = L[i]; g->len = 0; res = sim(gi, L[i]); }
    return res;
  }
  /* preferred start first: the start of the broad-run table, when it fits */
  Conf pref = {{0, 0}, {0, 3}, {1, 0}};
  if (n >= 4) { startconf[gi] = pref; g->len = 0; res = sim(gi, pref); if (res) return res; }
  for (int col0 = 0; col0 < 2 && !res; col0++)
    for (int r = 0; r < m && !res; r++)
      for (int c = 0; c < n && !res; c++)
        for (int col1 = 0; col1 < 2 && !res; col1++) {
          Conf x = {{0, r}, {0, c}, {col0, col1}};
          if (n >= 4 && r == 0 && c == 3 && col0 == 1 && col1 == 0) continue;
          if (excl && r == 0 && c == 0) continue;
          startconf[gi] = x; g->len = 0;
          res = sim(gi, x);
        }
  return res;
}
int main(int argc, char **argv) {
  tlimit = argc > 1 ? atof(argv[1]) : 60;
  int maxn = argc > 2 ? atoi(argv[2]) : 24, maxthin = argc > 3 ? atoi(argv[3]) : 5;
  int fixed = getenv("FIXED") ? atoi(getenv("FIXED")) : 1;
  for (int v = 0; v < NV; v++) {
    int wt = v / 20, rel = (v / 4) % 5;
    nmv[v] = wt == 0 ? (rel < 2 ? 1 : 5) : wt == 1 ? 4 : 3;
    nopt[v] = 2 * nmv[v]; act[v] = -1;
  }
  /* the broad-run table (theorem3_verify.py TABLE) */
  int T[13][6] = {
    {0,2,0,0, 1,2},{0,2,0,1, 0,2},{0,2,1,0, 1,4},
    {1,0,0,0, 0,1},{1,0,1,0, 1,3},
    {1,2,0,0, 0,2},{1,2,1,0, 0,1},
    {1,3,0,1, 0,1},{1,3,1,0, 0,2},
    {1,4,0,1, 0,1},{1,4,1,0, 1,3},
    {2,0,0,0, 1,2},{2,0,1,0, 0,1}};
  int unfix = getenv("UNFIX") ? atoi(getenv("UNFIX")) : 0;   /* bitmask over the 13 entries */
  for (int i = 0; i < 13; i++) {
    if (!fixed && !(T[i][0] == 0 && T[i][1] == 2 && T[i][2] != T[i][3])) continue;
    if (unfix >> i & 1) continue;
    act[vid(T[i][0], T[i][1], T[i][2], T[i][3])] = T[i][4] * 8 + T[i][5];
  }
  if (getenv("SLIDE")) {   /* the (1,1) pair slides clockwise round the boundary */
    act[vid(0, 2, 1, 1)] = 1 * 8 + 2;   /* open: p+1 */
    act[vid(1, 2, 1, 1)] = 1 * 8 + 1;   /* side, partner below: right */
    act[vid(2, 2, 1, 1)] = 1 * 8 + 1;   /* corner, partner cw: cw */
    act[vid(1, 3, 1, 1)] = 1 * 8 + 2;   /* side, partner on the left: down */
  }
  /* grid list: m <= n, m in 2..maxthin, n in m..maxn, ordered by (n, m) */
  excl = getenv("EXCL") ? 1 : 0;
  if (getenv("MAXV")) maxv = atoi(getenv("MAXV"));
  const char *only = getenv("ONLY");
  int gm1 = 0, gn1 = 0; if (getenv("GRID")) sscanf(getenv("GRID"), "%d,%d", &gm1, &gn1);  /* e.g. ONLY=3: only grids with short side 3 */
  NG = 0;
  for (int n = 2; n <= maxn; n++)
    for (int m = 2; m <= maxthin && m <= n; m++) {
      if (only && m != atoi(only)) continue;
      if (gm1 && !(m == gm1 && n == gn1)) continue;
      G[NG].m = m; G[NG].n = n; G[NG].M = 2 * m * n;
      G[NG].vis = malloc(sizeof(int) * G[NG].M * G[NG].M); memset(G[NG].vis, 0xff, sizeof(int) * G[NG].M * G[NG].M);
      G[NG].traj = malloc(sizeof(int) * (G[NG].M * G[NG].M + 1)); G[NG].len = 0;
      NG++;
    }
  if (getenv("GRIDS")) {   /* explicit ordered list "m,n;m,n;..." */
    NG = 0; const char *p = getenv("GRIDS");
    while (*p) { int m, n, k; if (sscanf(p, "%d,%d%n", &m, &n, &k) != 2) break; p += k; if (*p == ';') p++;
      G[NG].m = m; G[NG].n = n; G[NG].M = 2 * m * n;
      G[NG].vis = malloc(sizeof(int) * G[NG].M * G[NG].M); memset(G[NG].vis, 0xff, sizeof(int) * G[NG].M * G[NG].M);
      G[NG].traj = malloc(sizeof(int) * (G[NG].M * G[NG].M + 1)); G[NG].len = 0; NG++; }
  }
  t0 = clock();
  int res = solve(0);
  printf("excl %d maxv %d; grids: %d (short side 2..%d, long side <= %d), fixed=%d: %s; dfs nodes %lld, sim steps %lld, deepest grid index %d, %.1fs\n",
         excl, maxv, NG, maxthin, maxn, fixed, timeout ? "TIME LIMIT" : res ? "FOUND" : "EXHAUSTED, none", nodes, sims, deepest,
         (double)(clock() - t0) / CLOCKS_PER_SEC);
  return 0;
}
