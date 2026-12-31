/* Terminating exploration of grids by two robots with two colours (FSYNC, phi = 1, common
   chirality, towers allowed, a designated start per grid): model assembleChirality of
   MobilityMatters/Assemble/LuminousGridVariants.lean.

   Lazy DFS for ONE rule table that, on every grid of a list, from SOME start of a candidate
   list, reaches a configuration in which both robots stay and keep their colour (a terminal
   configuration), every node having been occupied before.

   Views and action codes as in search/grid-perpetual/theorem3_thin.c:
     wt  : 0 open, 1 side (frame: up = wall, right = clockwise), 2 corner
     rel : 0 alone, 1 tower, 2.. other robot: open 2 = at p; side 2 down, 3 left, 4 right;
           corner 2 cw neighbour, 3 ccw neighbour
     action colour*8 + move; open-nbr 0 stay, 1..4 = p, p+1, p+2, p+3; side 0 stay, 1 right,
     2 down, 3 left; corner 0 stay, 1 cw, 2 ccw.
   Restriction R1: at a symmetric view (open alone, open tower) the robot stays (it may change
   colour).  So every run is deterministic and the scheduler never has a choice.
   Sides >= 2: no node has two opposite walls, so these 42 views are all the views.

   Environment:
     GRIDS   "m,n;m,n;..."  ordered list of grids (required)
     FIX     "wt,rel,own,oc,col,mv;..."  preassigned views
     BLOCK   radius of the start block round the corners (default 2)
     STARTS  0: both robots in the block of the NW corner or of the NE corner (default)
             1: NW corner only
   argv[1]: time limit in seconds (CPU). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define NV 60
#define MAXG 400
#define MAXN 4096
static int act[NV], nopt[NV], nmv[NV];
static int DR[4] = {-1, 0, 1, 0}, DC[4] = {0, 1, 0, -1};
static long long nodes = 0, sims = 0;
static double tlimit; static clock_t t0;
static int timeout = 0;

static int vid(int wt, int rel, int own, int oc) { return ((wt * 5 + rel) * 2 + own) * 2 + oc; }
typedef struct { int r[2], c[2], col[2]; } Conf;
typedef struct { int m, n, limit; } Grid;
static Grid G[MAXG]; static int NG;
static int gm, gn;
static int inside(int r, int c) { return r >= 0 && r < gm && c >= 0 && c < gn; }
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
/* visited nodes of the current grid, with a trail for undoing */
static int vis[MAXN], trail[4 * MAXN * 16], ntrail, nvis;
static void mark(int k) { if (!vis[k]) { vis[k] = 1; trail[ntrail++] = k; nvis++; } }
static void undo(int to) { while (ntrail > to) { vis[trail[--ntrail]] = 0; nvis--; } }

static Conf startconf[MAXG]; static int steps_used[MAXG];
static int deepest = -1;
static void report(void) {
  printf("FOUND. Table:\n");
  for (int v = 0; v < NV; v++) if (act[v] >= 0)
    printf("%d,%d,%d,%d,%d,%d;", v / 20, (v / 4) % 5, (v / 2) % 2, v % 2, act[v] / 8, act[v] % 8);
  printf("\nStarts:\n");
  for (int g = 0; g < NG; g++) {
    Conf *x = &startconf[g];
    printf("  %d x %d: (%d,%d) col %d, (%d,%d) col %d; %d rounds\n", G[g].m, G[g].n, x->r[0], x->c[0],
           x->col[0], x->r[1], x->c[1], x->col[1], steps_used[g]);
  }
  fflush(stdout);
}
static int solve(int gi);
/* continue the simulation of grid gi from x, t rounds done */
static int sim(int gi, Conf x, int t) {
  nodes++;
  if ((nodes & 0x3ff) == 0 && (double)(clock() - t0) / CLOCKS_PER_SEC > tlimit) { timeout = 1; return -1; }
  Grid *g = &G[gi]; gm = g->m; gn = g->n;
  int base = ntrail, res = 0;
  for (;;) {
    mark(x.r[0] * gn + x.c[0]); mark(x.r[1] * gn + x.c[1]);
    if (t > g->limit) { res = 0; break; }
    int v[2], an[2], i;
    view(&x, 0, &v[0], &an[0]); view(&x, 1, &v[1], &an[1]);
    for (i = 0; i < 2; i++) if (act[v[i]] < 0) break;
    if (i < 2) {
      int vv = v[i], o, nm = nmv[vv];
      for (o = 0; o < nopt[vv] && res == 0; o++) {
        act[vv] = (o / nm) * 8 + o % nm;
        res = sim(gi, x, t);
        gm = g->m; gn = g->n;
      }
      act[vv] = -1;
      break;
    }
    sims++;
    Conf y = x; int moved = 0;
    for (i = 0; i < 2; i++) {
      int a = act[v[i]]; y.col[i] = a / 8; if (y.col[i] != x.col[i]) moved = 1;
      int d = wdir(v[i], an[i], a % 8);
      if (d >= 0) { int nr = x.r[i] + DR[d], nc = x.c[i] + DC[d]; if (inside(nr, nc)) { y.r[i] = nr; y.c[i] = nc; moved = 1; } }
    }
    if (!moved) {   /* terminal configuration */
      if (nvis == gm * gn) {
        /* save the visited set of this grid, go on, restore */
        int saved_n = ntrail - 0, *sv = malloc(sizeof(int) * (ntrail + 1)), k, snv = nvis;
        for (k = 0; k < ntrail; k++) sv[k] = trail[k];
        for (k = 0; k < ntrail; k++) vis[trail[k]] = 0;
        int sbase = base; ntrail = 0; nvis = 0;
        steps_used[gi] = t;
        res = solve(gi + 1);
        ntrail = 0; nvis = 0;
        for (k = 0; k < saved_n; k++) { vis[sv[k]] = 1; trail[ntrail++] = sv[k]; }
        nvis = snv; base = sbase; free(sv);
        gm = g->m; gn = g->n;
      } else res = 0;
      break;
    }
    x = y; t++;
  }
  undo(base);
  return res;
}
static int block = 2, startsmode = 0;
static int solve(int gi) {
  if (gi > deepest) {
    deepest = gi;
    fprintf(stderr, "reached grid %d (%d x %d) at %.1fs, nodes %lld\n", gi, gi < NG ? G[gi].m : 0, gi < NG ? G[gi].n : 0,
            (double)(clock() - t0) / CLOCKS_PER_SEC, nodes);
  }
  if (gi == NG) { report(); return 1; }
  Grid *g = &G[gi];
  int m = g->m, n = g->n, res = 0;
  gm = m; gn = n;
  /* nodes of the start blocks: NW corner, then NE corner */
  int pr[64], pc[64], np;
  for (int corner = 0; corner < (startsmode ? 1 : 2) && !res; corner++) {
    np = 0;
    for (int a = 0; a <= block; a++) for (int b = 0; a + b <= block; b++) {
      int r = a, c = corner == 0 ? b : n - 1 - b;
      if (r < m && c >= 0 && c < n) { pr[np] = r; pc[np] = c; np++; }
    }
    for (int i = 0; i < np && !res; i++) for (int j = i; j < np && !res; j++)
      for (int cols = 0; cols < 4 && !res; cols++) {
        if (i == j && cols == 2) continue;   /* a tower with colours (1,0) is the tower (0,1) */
        Conf x = {{pr[i], pr[j]}, {pc[i], pc[j]}, {cols >> 1, cols & 1}};
        startconf[gi] = x;
        res = sim(gi, x, 0);
        gm = m; gn = n;
        if (res < 0) return res;
      }
  }
  return res;
}
int main(int argc, char **argv) {
  tlimit = argc > 1 ? atof(argv[1]) : 60;
  for (int v = 0; v < NV; v++) {
    int wt = v / 20, rel = (v / 4) % 5;
    nmv[v] = wt == 0 ? (rel < 2 ? 1 : 5) : wt == 1 ? 4 : 3;
    nopt[v] = 2 * nmv[v]; act[v] = -1;
  }
  if (getenv("FIX")) {
    const char *p = getenv("FIX"); int a, b, c, d, e, f, k;
    while (sscanf(p, "%d,%d,%d,%d,%d,%d%n", &a, &b, &c, &d, &e, &f, &k) == 6) {
      act[vid(a, b, c, d)] = e * 8 + f; p += k; if (*p == ';') p++; }
  }
  if (getenv("BLOCK")) block = atoi(getenv("BLOCK"));
  if (getenv("STARTS")) startsmode = atoi(getenv("STARTS"));
  NG = 0; const char *p = getenv("GRIDS");
  if (!p) { fprintf(stderr, "GRIDS required\n"); return 1; }
  while (*p) { int m, n, k; if (sscanf(p, "%d,%d%n", &m, &n, &k) != 2) break; p += k; if (*p == ';') p++;
    G[NG].m = m; G[NG].n = n;
    G[NG].limit = getenv("LIMIT") ? atoi(getenv("LIMIT")) * (m + n) * (m + n) : 3 * (m + n) * (m + n) + 40;
    NG++; }
  t0 = clock();
  int res = solve(0);
  printf("grids: %d: %s; dfs nodes %lld, sim steps %lld, deepest grid index %d, %.1fs\n",
         NG, timeout ? "TIME LIMIT" : res > 0 ? "FOUND" : "EXHAUSTED, none", nodes, sims, deepest,
         (double)(clock() - t0) / CLOCKS_PER_SEC);
  return 0;
}
