/* Model checker for terminating ring exploration by 4 oblivious robots.
 *
 * Usage: mc <table-file> <mode>   mode = async | ssync
 *
 * Table file: first line n; then one line per multiset of 4 positions
 *   p0 p1 p2 p3 d0 d1 d2 d3   (p sorted, d_i = decision of a robot on p_i)
 * decision: 0 stay, 1 move to +1, 2 move to -1, 3 adversary chooses (+1 or -1).
 *
 * ASYNC (CORDA with instantaneous moves): a labelled robot either is idle or
 * holds a pending move (direction fixed at its Look). Steps:
 *   Look of idle robot i: decision on the CURRENT configuration; stay = null
 *     cycle (self loop, counts as a full cycle of i); move = becomes pending.
 *   Move of pending robot i: moves one edge, becomes idle (full cycle of i).
 * SSYNC: a non-empty set of robots executes atomic cycles together.
 * Terminal: no pending move and every robot decides stay.
 *
 * Checks:
 *  (L) no fair non-terminating execution: no reachable SCC of non-terminal
 *      states whose internal edges contain a full cycle of every robot;
 *  (E) exploration: no execution reaches a terminal state without some node
 *      ever being occupied (by rotation symmetry it suffices to test node 0).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int n, ASYNC;
static unsigned char *tab; /* n^4 * 4 */

static int dec_of(const int *pos, int i) {
  int s[4]; memcpy(s, pos, sizeof s);
  for (int a = 0; a < 4; a++) for (int b = a + 1; b < 4; b++) if (s[b] < s[a]) { int t = s[a]; s[a] = s[b]; s[b] = t; }
  long idx = (((long)s[0] * n + s[1]) * n + s[2]) * n + s[3];
  for (int k = 0; k < 4; k++) if (s[k] == pos[i]) return tab[idx * 4 + k];
  return 0;
}

/* state: pos[4], pend[4] (0 none, 1 +1, 2 -1) */
typedef struct { int pos[4]; int pend[4]; } St;

static long N3, NS; /* normalized: pos0 = 0 */
static long enc_norm(const St *s) {
  int p[4]; for (int i = 0; i < 4; i++) p[i] = ((s->pos[i] - s->pos[0]) % n + n) % n;
  long pc = 0; for (int i = 0; i < 4; i++) pc = pc * 3 + s->pend[i];
  return (((long)p[1] * n + p[2]) * n + p[3]) * 81 + pc;
}
static void dec_norm(long x, St *s) {
  long pc = x % 81; x /= 81;
  s->pos[3] = x % n; x /= n; s->pos[2] = x % n; x /= n; s->pos[1] = x; s->pos[0] = 0;
  for (int i = 3; i >= 0; i--) { s->pend[i] = pc % 3; pc /= 3; }
}
static long enc_abs(const St *s) {
  long x = 0; for (int i = 0; i < 4; i++) x = x * n + s->pos[i];
  long pc = 0; for (int i = 0; i < 4; i++) pc = pc * 3 + s->pend[i];
  return x * 81 + pc;
}
static void dec_abs(long x, St *s) {
  long pc = x % 81; x /= 81;
  for (int i = 3; i >= 0; i--) { s->pos[i] = x % n; x /= n; }
  for (int i = 3; i >= 0; i--) { s->pend[i] = pc % 3; pc /= 3; }
}

static int terminal(const St *s) {
  for (int i = 0; i < 4; i++) if (s->pend[i] || dec_of(s->pos, i)) return 0;
  return 1;
}

/* successors: arrays of next states and label masks (bit i = full cycle of robot i) */
#define MAXS 300
static int succ(const St *s, St *out, int *lab) {
  int k = 0;
  if (ASYNC) {
    for (int i = 0; i < 4; i++) {
      if (s->pend[i]) {
        out[k] = *s; out[k].pos[i] = (s->pos[i] + (s->pend[i] == 1 ? 1 : n - 1)) % n; out[k].pend[i] = 0; lab[k++] = 1 << i;
      } else {
        int d = dec_of(s->pos, i);
        if (d == 0) { out[k] = *s; lab[k++] = 1 << i; }
        else {
          if (d & 1) { out[k] = *s; out[k].pend[i] = 1; lab[k++] = 0; }
          if (d & 2) { out[k] = *s; out[k].pend[i] = 2; lab[k++] = 0; }
        }
      }
    }
  } else {
    int d[4]; for (int i = 0; i < 4; i++) d[i] = dec_of(s->pos, i);
    /* each robot: not activated, or activated with a choice */
    int opts[4][3], no[4];
    for (int i = 0; i < 4; i++) {
      no[i] = 0; opts[i][no[i]++] = -1; /* not activated */
      if (d[i] == 0) opts[i][no[i]++] = 0;
      if (d[i] & 1) opts[i][no[i]++] = 1;
      if (d[i] & 2) opts[i][no[i]++] = 2;
    }
    for (int a = 0; a < no[0]; a++) for (int b = 0; b < no[1]; b++) for (int c = 0; c < no[2]; c++) for (int e = 0; e < no[3]; e++) {
      int ch[4] = {opts[0][a], opts[1][b], opts[2][c], opts[3][e]};
      int m = 0; St t = *s;
      for (int i = 0; i < 4; i++) if (ch[i] >= 0) { m |= 1 << i; if (ch[i] == 1) t.pos[i] = (t.pos[i] + 1) % n; if (ch[i] == 2) t.pos[i] = (t.pos[i] + n - 1) % n; }
      if (!m) continue;
      out[k] = t; lab[k++] = m;
    }
  }
  return k;
}

static void show(const St *s) {
  int occ[64] = {0}; for (int i = 0; i < 4; i++) occ[s->pos[i]]++;
  printf("  config ");
  for (int v = 0; v < n; v++) printf("%c", occ[v] == 0 ? '.' : occ[v] == 1 ? 'o' : '0' + occ[v]);
  printf("  robots");
  for (int i = 0; i < 4; i++) printf(" %d%s", s->pos[i], s->pend[i] == 1 ? "+" : s->pend[i] == 2 ? "-" : "");
  printf("\n");
}

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage\n"); return 1; }
  FILE *f = fopen(argv[1], "r"); if (!f) { perror("table"); return 1; }
  ASYNC = strcmp(argv[2], "async") == 0;
  if (fscanf(f, "%d", &n) != 1) return 1;
  tab = calloc((size_t)n * n * n * n * 4, 1);
  int p[4], d[4];
  while (fscanf(f, "%d %d %d %d %d %d %d %d", &p[0], &p[1], &p[2], &p[3], &d[0], &d[1], &d[2], &d[3]) == 8) {
    long idx = (((long)p[0] * n + p[1]) * n + p[2]) * n + p[3];
    for (int k = 0; k < 4; k++) tab[idx * 4 + k] = d[k];
  }
  fclose(f);
  N3 = (long)n * n * n; NS = N3 * 81;
  St buf[MAXS]; int lab[MAXS];

  /* ---------- (L) reachability + Tarjan on normalized space ---------- */
  int *idx = malloc(NS * sizeof(int)); int *low = malloc(NS * sizeof(int));
  char *onst = calloc(NS, 1);
  for (long x = 0; x < NS; x++) idx[x] = -1;
  long *stk = malloc(NS * sizeof(long)); long sp = 0;
  long *cs = malloc(NS * sizeof(long)); int *cpos = malloc(NS * sizeof(int)); long csp = 0;
  int counter = 0; long nreach = 0, nterm = 0; int bad = 0;
  long *comp = malloc(NS * sizeof(long));
  for (int a = 1; a < n && !bad; a++) for (int b = 1; b < n; b++) for (int c = 1; c < n; c++) {
    if (a == b || b == c || a == c) continue;
    St s0 = {{0, a, b, c}, {0, 0, 0, 0}};
    long r = enc_norm(&s0);
    if (idx[r] >= 0) continue;
    /* iterative Tarjan */
    cs[csp] = r; cpos[csp] = 0; csp++;
    idx[r] = low[r] = counter++; stk[sp++] = r; onst[r] = 1; nreach++;
    while (csp) {
      long v = cs[csp - 1]; St sv; dec_norm(v, &sv);
      int ns = succ(&sv, buf, lab);
      if (cpos[csp - 1] < ns) {
        long w = enc_norm(&buf[cpos[csp - 1]]); cpos[csp - 1]++;
        if (idx[w] < 0) {
          idx[w] = low[w] = counter++; stk[sp++] = w; onst[w] = 1; nreach++;
          cs[csp] = w; cpos[csp] = 0; csp++;
        } else if (onst[w] && idx[w] < low[v]) low[v] = idx[w];
      } else {
        csp--;
        if (csp) { long u = cs[csp - 1]; if (low[v] < low[u]) low[u] = low[v]; }
        if (low[v] == idx[v]) {
          long cn = 0; long y;
          do { y = stk[--sp]; onst[y] = 0; comp[cn++] = y; low[y] = -2 - (int)(v % 1000000000); } while (y != v);
          /* mark component membership via low = -2 - tag; use idx of root as tag */
          int tag = idx[v];
          for (long q = 0; q < cn; q++) low[comp[q]] = -2 - tag;
          int labs = 0, hasterm = 0;
          for (long q = 0; q < cn; q++) {
            St sq; dec_norm(comp[q], &sq);
            if (terminal(&sq)) { hasterm = 1; nterm++; continue; }
            int k = succ(&sq, buf, lab);
            for (int j = 0; j < k; j++) { long w = enc_norm(&buf[j]); if (low[w] == -2 - tag) labs |= lab[j]; }
          }
          if (!hasterm && labs == 15) {
            printf("LIVELOCK: fair non-terminating SCC of %ld states, e.g.\n", cn);
            for (long q = 0; q < cn && q < 12; q++) { St sq; dec_norm(comp[q], &sq); show(&sq); }
            bad = 1;
          }
        }
      }
      if (bad) break;
    }
    if (bad) break;
  }
  printf("n=%d %s reachable(normalized)=%ld terminal=%ld liveness=%s\n", n, ASYNC ? "ASYNC" : "SSYNC", nreach, nterm, bad ? "FAIL" : "ok");
  free(idx); free(low); free(onst); free(stk); free(cs); free(cpos); free(comp);

  /* ---------- (E) exploration: avoid node 0 ---------- */
  long NA = (long)n * n * n * n * 81;
  char *vis = calloc(NA, 1); int *q = malloc(sizeof(int) * NA); int *par = malloc(sizeof(int) * NA); long qh = 0, qt = 0; int ebad = 0;
  for (int a = 1; a < n; a++) for (int b = 1; b < n; b++) for (int c = 1; c < n; c++) for (int e = 1; e < n; e++) {
    if (a == b || a == c || a == e || b == c || b == e || c == e) continue;
    St s0 = {{a, b, c, e}, {0, 0, 0, 0}};
    long r = enc_abs(&s0); if (!vis[r]) { vis[r] = 1; par[r] = -1; q[qt++] = r; }
  }
  /* parent pointers for a witness would be large; store only for small n */
  while (qh < qt && !ebad) {
    long cur = q[qh++]; St s; dec_abs(cur, &s);
    if (terminal(&s)) {
      printf("EXPLORATION FAIL: terminal without visiting node 0; shortest trace (+/- = pending move):\n");
      long tr[10000]; int tl = 0; for (long x = cur; x >= 0 && tl < 10000; x = par[x]) tr[tl++] = x;
      for (int t = tl - 1; t >= 0; t--) { St u; dec_abs(tr[t], &u); show(&u); }
      ebad = 1; break; }
    int k = succ(&s, buf, lab);
    for (int j = 0; j < k; j++) {
      int ok = 1; for (int i = 0; i < 4; i++) if (buf[j].pos[i] == 0) ok = 0;
      if (!ok) continue;
      long w = enc_abs(&buf[j]); if (!vis[w]) { vis[w] = 1; par[w] = (int)cur; q[qt++] = w; }
    }
  }
  printf("n=%d exploration=%s (states avoiding node 0: %ld)\n", n, ebad ? "FAIL" : "ok", qt);
  return (bad || ebad) ? 2 : 0;
}
