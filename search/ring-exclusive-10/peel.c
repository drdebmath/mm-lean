/* All-n check of the peel lemma for the rule R* with K robots (K odd).
   Rule R* on a gap word g[0..K-1] (robot r sits between g[r-1] and g[r]):
     - rigid (no axis): the lexmax mover moves (see rule());
     - symmetric, axis robot X with free neighbours: X moves (either way);
     - symmetric, X blocked: the two ends of X's block move outward.
   Peel lemma: from every symmetric word with X blocked (not the block), every SSYNC branch
   reaches the block or a word whose lambda (lexmax reading) exceeds lambda(S) within T moves,
   without towers and without deadlock.
   Modes:
     ./peel K T compressed CAP0 CAPD : all symmetric X-blocked words whose values, sorted,
         start at 0 (X blocked forces a 0) and have consecutive differences <= CAPD
         (CAP0 is unused because the minimum is 0).
     ./peel K T sum N : all symmetric X-blocked words with sum N (cross-check).
     ./peel K T dump N : print rule(g) for every word of sum N (for comparison with Python). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int K, T;
typedef struct { int g[16]; } W;

static void reading(const int *g, int s, int d, int *out) {
  for (int j = 0; j < K; j++) out[j] = g[((s + d * j) % K + K) % K];
}
static int cmpr(const int *a, const int *b) {
  for (int j = 0; j < K; j++) if (a[j] != b[j]) return a[j] < b[j] ? -1 : 1;
  return 0;
}
static void lam(const int *g, int *L) {
  int r[16]; int first = 1;
  for (int s = 0; s < K; s++) for (int d = -1; d <= 1; d += 2) {
    reading(g, s, d, r);
    if (first || cmpr(r, L) > 0) { memcpy(L, r, sizeof(int) * K); first = 0; }
  }
}
static int is_block(const int *g) {
  int nz = 0; for (int i = 0; i < K; i++) if (g[i]) nz++;
  return nz <= 1;
}
static int axis_robot(const int *g) {
  int a[16], b[16];
  for (int r = 0; r < K; r++) {
    reading(g, r, 1, a); reading(g, (r - 1 + K) % K, -1, b);
    if (cmpr(a, b) == 0) return r;
  }
  return -1;
}
/* moves: list of (robot, dir); returns count. For the axis robot two entries (same robot). */
static int rule(const int *g, int *mr, int *md) {
  int a = axis_robot(g);
  if (a < 0) {
    int L[16], r[16], cnt = 0;
    lam(g, L);
    int i = 1; while (i < K && L[i] == 0) i++;
    if (i >= K) return 0;
    for (int s = 0; s < K; s++) for (int d = -1; d <= 1; d += 2) {
      reading(g, s, d, r);
      if (cmpr(r, L) == 0) {
        int rob = d == 1 ? (s + i) % K : ((s - i + 1) % K + K) % K;
        mr[cnt] = rob; md[cnt] = d; cnt++;
      }
    }
    if (cnt != 1) { fprintf(stderr, "rigid with %d movers\n", cnt); exit(2); }
    return 1;
  }
  if (g[a] >= 1) { mr[0] = a; md[0] = 1; mr[1] = a; md[1] = -1; return 2; }
  int j = a, steps = 0;
  while (g[j % K] == 0) { j++; if (++steps > K) return 0; }
  int right = j % K;
  j = a + K; while (g[(j - 1) % K] == 0) j--;
  int left = j % K;
  if (right == left) return 0;
  mr[0] = right; md[0] = 1; mr[1] = left; md[1] = -1; return 2;
}
/* apply a set of moves; return 0 on tower. */
static int apply(const int *g, int m, const int *mr, const int *md, int *h) {
  int ent[16] = {0};
  memcpy(h, g, sizeof(int) * K);
  for (int t = 0; t < m; t++) {
    int gi = md[t] == 1 ? mr[t] : (mr[t] - 1 + K) % K;
    ent[gi]++;
  }
  for (int i = 0; i < K; i++) if (ent[i] > g[i]) return 0;
  for (int t = 0; t < m; t++) {
    int r = mr[t];
    if (md[t] == 1) { h[r]--; h[(r - 1 + K) % K]++; }
    else { h[(r - 1 + K) % K]--; h[r]++; }
  }
  return 1;
}
static long nodes, maxdepth_seen;
static int LS[16];
static const char *fail;
/* returns 1 if every branch from g reaches block or lambda > LS within T - depth moves */
static int ok(const int *g, int depth) {
  nodes++;
  int L[16]; lam(g, L);
  if (is_block(g) || cmpr(L, LS) > 0) { if (depth > maxdepth_seen) maxdepth_seen = depth; return 1; }
  if (depth == T) { fail = "horizon"; return 0; }
  int mr[4], md[4]; int m = rule(g, mr, md);
  if (m == 0) { fail = "deadlock"; return 0; }
  int h[16];
  if (m == 1 || mr[0] == mr[1]) { /* one robot (rigid or axis) */
    for (int t = 0; t < m; t++) {
      if (!apply(g, 1, mr + t, md + t, h)) { fail = "tower"; return 0; }
      if (!ok(h, depth + 1)) return 0;
    }
    return 1;
  }
  /* twin pair: first alone, second alone, both */
  int sel[3][2] = {{0, -1}, {1, -1}, {0, 1}};
  for (int c = 0; c < 3; c++) {
    int r2[2], d2[2], mm = 0;
    for (int q = 0; q < 2; q++) if (sel[c][q] >= 0) { r2[mm] = mr[sel[c][q]]; d2[mm] = md[sel[c][q]]; mm++; }
    if (!apply(g, mm, r2, d2, h)) { fail = "tower"; return 0; }
    if (!ok(h, depth + 1)) return 0;
  }
  return 1;
}
static long checked, bad;
static void check_word(const int *g) {
  if (is_block(g)) return;
  int a = axis_robot(g);
  if (a < 0 || g[a] != 0) return;
  /* constant words (periodic) excluded */
  /* periodic words (a non-trivial rotation symmetry) excluded: they need gcd(n,K) > 1 */
  for (int p = 1; p < K; p++) if (K % p == 0) {
    int per = 1; for (int i = 0; i < K; i++) if (g[i] != g[(i + p) % K]) per = 0;
    if (per) return;
  }
  checked++;
  lam(g, LS); fail = 0;
  if (!ok(g, 0)) {
    bad++;
    { int sm = 0; for (int i = 0; i < K; i++) sm += g[i]; printf("FAIL (%s) N=%d:", fail, sm); for (int i = 0; i < K; i++) printf(" %d", g[i]); printf("\n"); }
  }
}
/* symmetric words about robot 0: g[i] = g[K-1-i]; half = g[0..(K-1)/2]; X = robot 0 sits
   between g[K-1] and g[0], so X blocked iff g[0] == 0. Free: g[1..(K-1)/2]. */
static int H;
int main(int argc, char **argv) {
  K = atoi(argv[1]); T = atoi(argv[2]);
  H = (K - 1) / 2;
  if (!strcmp(argv[3], "dump")) {
    int N = atoi(argv[4]); int g[16];
    /* enumerate compositions */
    int idx[16] = {0};
    long total = 0;
    for (;;) {
      int s = 0; for (int i = 0; i < K - 1; i++) s += idx[i];
      if (s <= N) {
        for (int i = 0; i < K - 1; i++) g[i] = idx[i];
        g[K - 1] = N - s;
        if (!is_block(g)) {
          int mr[4], md[4]; int m = rule(g, mr, md);
          for (int i = 0; i < K; i++) printf("%d ", g[i]);
          printf(":");
          for (int t = 0; t < m; t++) printf(" %d,%d", mr[t], md[t]);
          printf("\n"); total++;
        }
      }
      int p = 0; while (p < K - 1 && ++idx[p] > N) { idx[p] = 0; p++; }
      if (p == K - 1) break;
    }
    return 0;
  }
  int capd = 0, sumN = -1;
  if (!strcmp(argv[3], "compressed")) capd = atoi(argv[5]);
  else sumN = atoi(argv[4]);
  int maxv = capd ? capd * H : sumN;
  int x[16];
  long long lim = 1; for (int i = 0; i < H; i++) lim *= (maxv + 1);
  for (long long code = 0; code < lim; code++) {
    long long c = code;
    for (int i = 1; i <= H; i++) { x[i] = c % (maxv + 1); c /= (maxv + 1); }
    int g[16]; g[0] = 0;
    for (int i = 1; i <= H; i++) g[i] = x[i];
    for (int i = 0; i < K; i++) g[K - 1 - i] = g[i];
    /* g[i] for i in 0..H-1 mirrored to K-1-i; middle gap g[H] is the opposite gap (self-mirror) */
    for (int i = 0; i < H; i++) g[K - 1 - i] = g[i];
    if (sumN >= 0) { int s = 0; for (int i = 0; i < K; i++) s += g[i]; if (s != sumN) continue; }
    else {
      /* keep only compressed words: sorted distinct values from 0 with gaps <= capd */
      int v[16], m = 0;
      for (int i = 0; i < K; i++) { int seen = 0; for (int j = 0; j < m; j++) if (v[j] == g[i]) seen = 1; if (!seen) v[m++] = g[i]; }
      for (int i = 0; i < m; i++) for (int j = i + 1; j < m; j++) if (v[j] < v[i]) { int t = v[i]; v[i] = v[j]; v[j] = t; }
      int okc = 1; for (int i = 1; i < m; i++) if (v[i] - v[i - 1] > capd) okc = 0;
      if (!okc) continue;
    }
    check_word(g);
  }
  printf("K=%d T=%d checked=%ld bad=%ld nodes=%ld deepest=%ld\n", K, T, checked, bad, nodes, maxdepth_seen);
  return bad != 0;
}
