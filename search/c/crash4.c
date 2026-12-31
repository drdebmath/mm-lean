/* Crash-tolerant perpetual ring exploration, FSYNC, visibility 1, one colour (oblivious robots),
   k robots (k <= 4), at most one crash. Exhaustive over all decision tables.

   For a table, the game graph has one state per (multiset of correct positions, position of the
   crashed robot or none). The adversary chooses directions on symmetric views and may crash one
   correct robot at any time (it then stays forever). A state is *losing for the algorithm* if the
   adversary can reach a cycle avoiding some node x (a crashed robot on x visits x forever).
   Computed as: K_x = states with an infinite path avoiding x (prune sinks), then backward closure.

   Phase A uses only crash-free moves (cheap filter); phase B the full game.
   Output: tables with at least one surviving start, and the starts.

   usage: crash4 n k [phaseA-only]
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int n, K;
static int nviews, vo[32], va[32], vb[32], vsym[32];
static int vidx[6][6][6];
static int T[32];               /* decision per view: 0 S, 1 A/M, 2 B */

/* states: sorted correct positions (K or K-1 of them) + crash position (or n = none) */
#define MAXS 2000000
static int nst;
static int st_pos[MAXS][5], st_m[MAXS], st_c[MAXS];
static int *code2st;            /* code -> state index */
static int pw[6];

static int encode(const int *p, int m, int c) {
  int code = 0;
  for (int i = 0; i < m; i++) code = code * n + p[i];
  /* m determined by c: if c == n (no crash) m = K else m = K-1 */
  return code * (n + 1) + c;
}

static void gen_states(void) {
  int maxcode = 1;
  for (int i = 0; i < K; i++) maxcode *= n;
  maxcode = maxcode * (n + 1) + n + 1;
  code2st = malloc(sizeof(int) * maxcode);
  for (int i = 0; i < maxcode; i++) code2st[i] = -1;
  nst = 0;
  int p[5];
  for (int c = 0; c <= n; c++) {
    int m = (c == n) ? K : K - 1;
    /* nondecreasing sequences of length m */
    for (int i = 0; i < m; i++) p[i] = 0;
    while (1) {
      int code = encode(p, m, c);
      code2st[code] = nst;
      memcpy(st_pos[nst], p, sizeof(int) * m); st_m[nst] = m; st_c[nst] = c; nst++;
      int j = m - 1;
      while (j >= 0 && p[j] == n - 1) j--;
      if (j < 0) break;
      p[j]++;
      for (int t = j + 1; t < m; t++) p[t] = p[j];
      if (m == 0) break;
    }
  }
}

static int cmpint(const void *a, const void *b) { return *(const int *)a - *(const int *)b; }

/* successors */
static int *adj_start, *adj;    /* CSR */
static int nedges, cap;

static void add_edge(int t) {
  if (nedges >= cap) { cap = cap * 2 + 1024; adj = realloc(adj, sizeof(int) * cap); }
  adj[nedges++] = t;
}

static int cnt_at(int s, int x) {
  int r = 0;
  for (int i = 0; i < st_m[s]; i++) r += st_pos[s][i] == x;
  if (st_c[s] == x) r++;
  return r;
}

static void successors(int s, int allow_crash) {
  int m = st_m[s];
  int dest[5][2], nd[5];
  for (int i = 0; i < m; i++) {
    int x = st_pos[s][i];
    int o = cnt_at(s, x), l = cnt_at(s, (x + n - 1) % n), r = cnt_at(s, (x + 1) % n);
    int a = l < r ? l : r, b = l < r ? r : l;
    int v = vidx[o][a][b];
    int d = T[v];
    if (d == 0) { dest[i][0] = x; nd[i] = 1; }
    else if (l == r) { dest[i][0] = (x + n - 1) % n; dest[i][1] = (x + 1) % n; nd[i] = 2; }
    else if (d == 1) { dest[i][0] = (l < r) ? (x + n - 1) % n : (x + 1) % n; nd[i] = 1; }
    else { dest[i][0] = (l > r) ? (x + n - 1) % n : (x + 1) % n; nd[i] = 1; }
  }
  /* crash choice: -1 none, else robot index j crashes now (stays) */
  int lo = -1, hi = (allow_crash && st_c[s] == n) ? m - 1 : -1;
  for (int j = lo; j <= hi; j++) {
    int idx[5] = {0};
    while (1) {
      int p[5], q = 0, c = st_c[s];
      for (int i = 0; i < m; i++) {
        if (i == j) { c = st_pos[s][i]; continue; }
        p[q++] = dest[i][idx[i]];
      }
      qsort(p, q, sizeof(int), cmpint);
      add_edge(code2st[encode(p, q, c)]);
      int i = 0;
      while (i < m) {
        if (i != j && idx[i] + 1 < nd[i]) { idx[i]++; break; }
        idx[i] = 0; i++;
      }
      if (i == m) break;
    }
  }
}

static char *bad, *alive;
static int *outdeg, *queue;
static int *radj_start, *radj;

static void build(int allow_crash) {
  nedges = 0;
  for (int s = 0; s < nst; s++) {
    adj_start[s] = nedges;
    if (!allow_crash && st_c[s] != n) continue;
    successors(s, allow_crash);
  }
  adj_start[nst] = nedges;
}

static int contains(int s, int x) {
  if (st_c[s] == x) return 1;
  for (int i = 0; i < st_m[s]; i++) if (st_pos[s][i] == x) return 1;
  return 0;
}

/* compute bad[]: states from which the adversary can avoid some node forever */
static void solve(int allow_crash) {
  /* reverse graph */
  memset(radj_start, 0, sizeof(int) * (nst + 1));
  for (int s = 0; s < nst; s++) for (int e = adj_start[s]; e < adj_start[s + 1]; e++) radj_start[adj[e] + 1]++;
  for (int s = 0; s < nst; s++) radj_start[s + 1] += radj_start[s];
  int *fill = malloc(sizeof(int) * nst);
  memcpy(fill, radj_start, sizeof(int) * nst);
  for (int s = 0; s < nst; s++) for (int e = adj_start[s]; e < adj_start[s + 1]; e++) radj[fill[adj[e]]++] = s;
  free(fill);
  memset(bad, 0, nst);
  for (int x = 0; x < n; x++) {
    /* K_x: prune sinks inside S_x */
    int qh = 0, qt = 0;
    for (int s = 0; s < nst; s++) {
      alive[s] = 0;
      if (!allow_crash && st_c[s] != n) continue;
      if (contains(s, x)) continue;
      alive[s] = 1;
    }
    for (int s = 0; s < nst; s++) if (alive[s]) {
      int d = 0;
      for (int e = adj_start[s]; e < adj_start[s + 1]; e++) d += alive[adj[e]];
      outdeg[s] = d;
      if (d == 0) queue[qt++] = s;
    }
    while (qh < qt) {
      int s = queue[qh++];
      if (!alive[s]) continue;
      alive[s] = 0;
      for (int e = radj_start[s]; e < radj_start[s + 1]; e++) {
        int p = radj[e];
        if (alive[p] && --outdeg[p] == 0) queue[qt++] = p;
      }
    }
    for (int s = 0; s < nst; s++) if (alive[s]) bad[s] = 1;
  }
  /* backward closure */
  int qh = 0, qt = 0;
  for (int s = 0; s < nst; s++) if (bad[s]) queue[qt++] = s;
  while (qh < qt) {
    int s = queue[qh++];
    for (int e = radj_start[s]; e < radj_start[s + 1]; e++) {
      int p = radj[e];
      if (!bad[p]) { bad[p] = 1; queue[qt++] = p; }
    }
  }
}

int main(int argc, char **argv) {
  n = atoi(argv[1]); K = atoi(argv[2]);
  int phaseA_only = argc > 3;
  nviews = 0;
  for (int o = 1; o <= K; o++) for (int a = 0; a < K; a++) for (int b = a; b < K; b++)
    if (o + a + b <= K) { vo[nviews] = o; va[nviews] = a; vb[nviews] = b; vsym[nviews] = a == b; vidx[o][a][b] = nviews; nviews++; }
  gen_states();
  adj_start = malloc(sizeof(int) * (nst + 1)); radj_start = malloc(sizeof(int) * (nst + 1));
  cap = 1 << 20; adj = malloc(sizeof(int) * cap); radj = NULL;
  bad = malloc(nst); alive = malloc(nst); outdeg = malloc(sizeof(int) * nst); queue = malloc(sizeof(int) * nst * 4);
  long total = 1;
  for (int v = 0; v < nviews; v++) total *= vsym[v] ? 2 : 3;
  fprintf(stderr, "n=%d k=%d views=%d tables=%ld states=%d\n", n, K, nviews, total, nst);
  long survA = 0, survB = 0;
  long tmax = getenv("TMAX") ? atol(getenv("TMAX")) : total;
  long shard = getenv("SHARD") ? atol(getenv("SHARD")) : 0, nsh = getenv("NSHARDS") ? atol(getenv("NSHARDS")) : 1, done_ = 0;
  for (long t = shard; t < total && t < tmax; t += nsh) {
    done_++;
    long r = t;
    for (int v = 0; v < nviews; v++) { int base = vsym[v] ? 2 : 3; T[v] = r % base; r /= base; }
    /* phase A: crash-free */
    build(0);
    radj = realloc(radj, sizeof(int) * (nedges + 1));
    solve(0);
    int any = 0;
    for (int s = 0; s < nst; s++) if (st_c[s] == n && !bad[s]) { any = 1; break; }
    if (!any) continue;
    survA++;
    if (phaseA_only) continue;
    build(1);
    radj = realloc(radj, sizeof(int) * (nedges + 1));
    solve(1);
    int first = 1;
    for (int s = 0; s < nst; s++) if (st_c[s] == n && !bad[s]) {
      if (first) {
        survB++; first = 0;
        printf("table %ld:", t);
        for (int v = 0; v < nviews; v++) printf(" %d%d%d=%c", vo[v], va[v], vb[v], vsym[v] ? "SM"[T[v]] : "SAB"[T[v]]);
        printf("\n  starts:");
      }
      printf(" (");
      for (int i = 0; i < st_m[s]; i++) printf("%d%s", st_pos[s][i], i + 1 < st_m[s] ? "," : "");
      printf(")");
    }
    if (!first) { printf("\n"); fflush(stdout); }
    if (done_ % 1000000 == 0) fprintf(stderr, "  %ld/%ld  survive crash-free: %ld  survive crash: %ld\n", t, total, survA, survB);
  }
  fprintf(stderr, "DONE n=%d k=%d: tables surviving crash-free %ld, surviving one crash %ld\n", n, K, survA, survB);
  return 0;
}
