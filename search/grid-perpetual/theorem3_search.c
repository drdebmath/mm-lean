/* Theorem 3 of [Bramas2023Chirality]: bounded search for ONE two-robot, two-colour rule table
   that explores BOTH the NA x NA and the NB x NB grid perpetually (FSYNC, phi = 1, common
   chirality, towers allowed), the model of Assemble/LuminousGridPerpetual.lean.

   Restriction R1: at the two rotation-symmetric views (a free robot in the open, a tower in the
   open) the move is `stay' (only the colour may change), so the scheduler never has a choice and
   every execution is deterministic.

   Views are written relationally (equivalent to a rule on the canonical views, since a view
   with a wall or a visible robot has a unique realising rotation):
     wt  : 0 open, 1 side (one wall, frame: up = wall, right = clockwise), 2 corner
     rel : 0 alone, 1 tower, 2.. position of the other robot
           open: 2 = at p (the frame's forward is p);  side: 2 down, 3 left, 4 right;
           corner: 2 cw neighbour, 3 ccw neighbour
     own, oc : own colour, other's colour (oc = 0 when alone)
   Actions: (colour, move); move codes: open-nbr 0 stay, 1..4 = p, p+1, p+2, p+3;
   side 0 stay, 1 right, 2 down, 3 left; corner 0 stay, 1 cw, 2 ccw; symmetric views: stay.

   Lazy DFS: simulate; when a view without an action is met, branch over its actions.  The run
   is deterministic, so a repeated configuration closes the lasso; the branch succeeds on that
   grid iff the cycle covers every node.

   Starts (complete for R1, see the report): the open travelling pair is a straight run
   (theorem3_open.py); up to colour swap either the column run (V01 = follow, V10 = lead) or
   the broad run (V01 = p+1, V10 = p+3).  Any exploring cycle contains the run passing through
   a central node, rotated to head north (column run) or east (broad run).
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXN 16
#define NV 60
static int act[NV];          /* -1 unassigned, else colour*8 + move */
static int nopt[NV];
static int DR[4] = {-1, 0, 1, 0}, DC[4] = {0, 1, 0, -1};
static long long nodes = 0, sims = 0, found = 0, leaves11 = 0;
static double tlimit;
static clock_t t0;
static int runtype;          /* 0 column, 1 broad */
static int stopfirst = 1;
static int exclusive = 0;

static int vid(int wt, int rel, int own, int oc) { return ((wt * 5 + rel) * 2 + own) * 2 + oc; }

typedef struct { int r[2], c[2], col[2]; } Conf;

typedef struct {
  int N;
  int *traj;   /* state keys */
  int *vis;    /* key -> time */
  int len;
  int maxlen;
} Grid;

static Grid G[2];
static int NS[2]; static Conf S[2][8];

static int keyof(int N, Conf *x) {
  int a = ((x->r[0] * N + x->c[0]) * 2 + x->col[0]);
  int b = ((x->r[1] * N + x->c[1]) * 2 + x->col[1]);
  int M = N * N * 2;
  if (a > b) { int t = a; a = b; b = t; }
  return a * M + b;
}

static int inside(int N, int r, int c) { return r >= 0 && r < N && c >= 0 && c < N; }

/* compute view id and the frame anchor (a world direction) for robot i */
static void view(int N, Conf *x, int i, int *v, int *anchor) {
  int r = x->r[i], c = x->c[i], j = 1 - i;
  int walls[4], nw = 0, d;
  for (d = 0; d < 4; d++) { walls[d] = !inside(N, r + DR[d], c + DC[d]); nw += walls[d]; }
  int tower = (x->r[j] == r && x->c[j] == c);
  int od = -1;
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
    else {
      int rel = od == (w + 2) % 4 ? 2 : od == (w + 3) % 4 ? 3 : 4;
      *v = vid(1, rel, own, oc);
    }
  } else { /* corner, sides >= 2 */
    int w = 0; for (d = 0; d < 4; d++) if (walls[d] && walls[(d + 1) % 4]) w = d;
    *anchor = w;
    if (tower) *v = vid(2, 1, own, oc);
    else if (od < 0) *v = vid(2, 0, own, 0);
    else *v = vid(2, od == (w + 2) % 4 ? 2 : 3, own, oc);
  }
}

static int wdir(int v, int anchor, int mv) {  /* world direction or -1 */
  int wt = v / 20, rel = (v / 4) % 5;
  if (mv == 0) return -1;
  if (wt == 0) { if (rel < 2) return -1; return (anchor + mv - 1) % 4; }
  if (wt == 1) return (anchor + mv) % 4;          /* 1 right, 2 down, 3 left */
  return (anchor + mv + 1) % 4;                   /* 1 cw = w+2, 2 ccw = w+3 */
}

static int g_cover[MAXN * MAXN];
static int covers(Grid *g, int from) {
  int N = g->N, cnt = 0, t;
  static int stamp = 0; stamp++;
  for (t = from; t < g->len; t++) {
    int k = g->traj[t], M = N * N * 2;
    int a = (k / M) / 2, b = (k % M) / 2;
    if (g_cover[a] != stamp) { g_cover[a] = stamp; cnt++; }
    if (g_cover[b] != stamp) { g_cover[b] = stamp; cnt++; }
  }
  return cnt == N * N;
}

/* lock-step search: both grids are simulated alternately with the same partial table, so a
   branch dies as soon as EITHER grid closes a lasso that does not cover it. */
static int sidx[2];
static void report(void) {
  found++;
  printf("FOUND table (grid %d start %d / grid %d start %d):\n", G[0].N, sidx[0], G[1].N, sidx[1]);
  for (int v = 0; v < NV; v++) if (act[v] >= 0)
    printf("  view wt=%d rel=%d own=%d oc=%d -> colour %d move %d\n", v / 20, (v / 4) % 5,
           (v / 2) % 2, v % 2, act[v] / 8, act[v] % 8);
  fflush(stdout);
}
static int maxdepth = 0, depth = 0;
static int used[NV]; static int maxv = 1000;
static int knuth = 0; static double kw = 1, kest = 0;
static long long hist[64]; static int vorder[64]; static long long vcount[64][NV];
static int search2(Conf x0, Conf x1, int done0, int done1) {
  nodes++;
  if (depth > maxdepth) maxdepth = depth;
  if ((nodes & 0xfff) == 0 && (double)(clock() - t0) / CLOCKS_PER_SEC > tlimit) return -1;
  Conf X[2] = {x0, x1}; int done[2] = {done0, done1};
  int base[2] = {G[0].len, G[1].len};
  int res = 0;
  for (;;) {
    if (done[0] && done[1]) { report(); res = stopfirst ? 1 : 0; break; }
    int gi;
    int branched = 0, failed = 0;
    for (gi = 0; gi < 2; gi++) {
      if (done[gi]) continue;
      Grid *g = &G[gi]; int N = g->N; Conf *x = &X[gi];
      int k = keyof(N, x);
      int tv = g->vis[k];
      if (tv >= 0 && tv < g->len && g->traj[tv] == k) {
        if (covers(g, tv)) { done[gi] = 1; if (gi == 0) leaves11++; continue; }
        failed = 1; break;
      }
      int v[2], an[2], i;
      view(N, x, 0, &v[0], &an[0]);
      view(N, x, 1, &v[1], &an[1]);
      for (i = 0; i < 2; i++) if (act[v[i]] < 0) break;
      if (i < 2) {
        if (depth >= maxv) { failed = 1; break; }
        int vv = v[i], o;
        int wt = vv / 20, rel = (vv / 4) % 5;
        int nm = wt == 0 ? (rel < 2 ? 1 : 5) : wt == 1 ? 4 : 3;
        hist[depth]++; vcount[depth][vv]++;
        depth++;
        if (knuth) {
          o = rand() % nopt[vv]; kw *= nopt[vv]; kest += kw;
          act[vv] = (o / nm) * 8 + o % nm;
          res = search2(X[0], X[1], done[0], done[1]);
          act[vv] = -1; depth--; branched = 1; break;
        }
        for (o = 0; o < nopt[vv] && !res; o++) {
          act[vv] = (o / nm) * 8 + o % nm;
          res = search2(X[0], X[1], done[0], done[1]);
          act[vv] = -1;
        }
        depth--;
        branched = 1; break;
      }
      g->vis[k] = g->len; g->traj[g->len++] = k;
      used[v[0]] = used[v[1]] = 1;
      sims++;
      Conf y = *x;
      for (i = 0; i < 2; i++) {
        int a = act[v[i]];
        y.col[i] = a / 8;
        int d = wdir(v[i], an[i], a % 8);
        if (d >= 0) {
          int nr = x->r[i] + DR[d], nc = x->c[i] + DC[d];
          if (inside(N, nr, nc)) { y.r[i] = nr; y.c[i] = nc; }
        }
      }
      if (exclusive) {
        if (y.r[0] == y.r[1] && y.c[0] == y.c[1]) { failed = 1; break; }
        if (y.r[0] == x->r[1] && y.c[0] == x->c[1] && y.r[1] == x->r[0] && y.c[1] == x->c[0]) { failed = 1; break; }
      }
      *x = y;
    }
    if (failed || branched) break;
  }
  G[0].len = base[0]; G[1].len = base[1];
  return res;
}

static Conf mk(int r0, int c0, int r1, int c1) { Conf x = {{r0, r1}, {c0, c1}, {0, 1}}; return x; }

int main(int argc, char **argv) {
  int NA = argc > 1 ? atoi(argv[1]) : 11, NB = argc > 2 ? atoi(argv[2]) : 10;
  runtype = argc > 3 ? atoi(argv[3]) : 0;
  tlimit = argc > 4 ? atof(argv[4]) : 60;
  stopfirst = argc > 5 ? atoi(argv[5]) : 1;
  exclusive = getenv("EXCL") ? 1 : 0;
  if (getenv("MAXV")) maxv = atoi(getenv("MAXV"));
  int i, v;
  for (v = 0; v < NV; v++) {
    int wt = v / 20, rel = (v / 4) % 5;
    int nm = wt == 0 ? (rel < 2 ? 1 : 5) : wt == 1 ? 4 : 3;
    nopt[v] = 2 * nm; act[v] = -1;
  }
  /* the open run, fixed */
  if (runtype == 0) { act[vid(0, 2, 0, 1)] = 0 * 8 + 1; act[vid(0, 2, 1, 0)] = 1 * 8 + 3; }
  else { act[vid(0, 2, 0, 1)] = 0 * 8 + 2; act[vid(0, 2, 1, 0)] = 1 * 8 + 4; }
  if (getenv("MW")) {   /* preload the marker/walker table (sanity check) */
    int o, w, r;
    for (o = 0; o < 2; o++) {
      act[vid(0, 0, o, 0)] = (1 - o) * 8;
      act[vid(1, 0, o, 0)] = (1 - o) * 8 + 1;
      for (w = 0; w < 2; w++) { for (r = 1; r < 5; r++) { act[vid(1, r, o, w)] = o * 8; act[vid(0, 1, o, w)] = o * 8; }
                                for (r = 1; r < 4; r++) act[vid(2, r, o, w)] = o * 8; }
    }
    act[vid(1,0,0,0)] = 1*8+1; act[vid(1,0,1,0)] = 0*8+1;
    act[vid(0,2,0,0)] = 1*8+2; act[vid(0,2,1,1)] = 1*8+4;
    act[vid(2,0,0,0)] = 1*8+1; act[vid(2,0,1,0)] = 0*8+0;
    act[vid(1,2,1,0)] = 1*8+1; act[vid(1,3,1,0)] = 0*8+1; act[vid(1,4,0,1)] = 0*8+2;
    act[vid(1,2,0,1)] = 0*8+2; act[vid(1,2,0,0)] = 0*8+1; act[vid(1,2,1,1)] = 0*8+3;
  }
  /* SKEL: keep only part of the marker/walker table (bits: 1 free, 2 lone side, 4 lone corner,
     8 arrival and split rules (1,0,down),(1,0,left),(0,1,right)); everything else is searched */
  if (getenv("SKEL")) {
    int sk = atoi(getenv("SKEL")), o;
    for (o = 0; o < 2; o++) {
      if (sk & 1) act[vid(0, 0, o, 0)] = (1 - o) * 8;
      if (sk & 2) act[vid(1, 0, o, 0)] = (1 - o) * 8 + 1;
    }
    if (sk & 4) { act[vid(2,0,0,0)] = 1*8+1; act[vid(2,0,1,0)] = 0*8+0; }
    if (sk & 8) { act[vid(1,2,1,0)] = 1*8+1; act[vid(1,3,1,0)] = 0*8+1; act[vid(1,4,0,1)] = 0*8+2; }
  }
  int Ns[2] = {NA, NB};
  for (i = 0; i < 2; i++) {
    int N = Ns[i];
    G[i].N = N; int M = N * N * 2;
    G[i].vis = malloc(sizeof(int) * M * M); memset(G[i].vis, 0xff, sizeof(int) * M * M);
    G[i].maxlen = M * M + 1; G[i].traj = malloc(sizeof(int) * G[i].maxlen); G[i].len = 0;
    NS[i] = 0;
    /* central nodes: rows/cols with |2x - (N-1)| <= 1 */
    for (int a = 0; a < N; a++) {
      if (abs(2 * a - (N - 1)) > 1) continue;
      if (runtype == 0) {         /* column run heading north through a central node of column a */
        int rc = N / 2; if (rc - 1 < 2) rc = 3;
        S[i][NS[i]++] = mk(rc, a, rc - 1, a);
      } else {                    /* broad run heading east: robot 0 at row r, robot 1 at r-1 */
        S[i][NS[i]++] = mk(a, N / 2, a - 1, N / 2);
        S[i][NS[i]++] = mk(a + 1, N / 2, a, N / 2);
      }
    }
  }
  t0 = clock();
  int res = 0;
  if (getenv("KNUTH")) {
    knuth = 1; int P = atoi(getenv("KNUTH")); double tot = 0, mx = 0; srand(12345);
    for (int p = 0; p < P; p++) {
      kw = 1; kest = 1; G[0].len = 0; G[1].len = 0;
      search2(S[0][0], S[1][0], 0, 0);
      tot += kest; if (kest > mx) mx = kest;
    }
    printf("Knuth estimate of the number of DFS nodes (start pair 0,0): mean %.3g (max probe %.3g) over %d probes\n", tot / P, mx, P);
    return 0;
  }
  for (i = 0; i < NS[0] && res == 0; i++)
    for (int j = 0; j < NS[1] && res == 0; j++) {
      G[0].len = 0; G[1].len = 0; sidx[0] = i; sidx[1] = j;
      res = search2(S[0][i], S[1][j], 0, 0);
    }
  if (getenv("PROF")) for (int d = 0; d < 40; d++) if (hist[d]) {
    printf("depth %2d: %lld branchings; views:", d, hist[d]);
    for (int v = 0; v < NV; v++) if (vcount[d][v]) printf(" (%d,%d,%d,%d):%lld", v / 20, (v / 4) % 5, (v / 2) % 2, v % 2, vcount[d][v]);
    printf("\n"); }
  if (getenv("USED")) { int u = 0; for (int v = 0; v < NV; v++) if (used[v]) { u++; printf(" (%d,%d,%d,%d)", v / 20, (v / 4) % 5, (v / 2) % 2, v % 2); } printf("\nviews used: %d\n", u); }
  double el = (double)(clock() - t0) / CLOCKS_PER_SEC;
  printf("grids %d,%d runtype %d starts %d/%d: %s; dfs nodes %lld, sim steps %lld, tables exploring grid %d: %lld, found %lld, max depth %d, %.1fs\n",
         NA, NB, runtype, NS[0], NS[1], res < 0 ? "TIME LIMIT" : res ? "FOUND" : "EXHAUSTED, none",
         nodes, sims, NA, leaves11, found, maxdepth, el);
  return 0;
}
