/* Per-start labelled model checker for 4 oblivious robots on C_n (Stage 0 cross-check of
 * proof/ring-async-stop-search-plan.md).  Derived from search/ring-odd-async/mc.c: the same table
 * file format, the same step semantics (SSYNC: any non-empty set of robots does atomic cycles;
 * ASYNC: Look of an idle robot fixes a pending move, Move executes it; stay = null cycle) and
 * the same fairness (an SCC is fair iff its internal edges contain a full cycle of every robot).
 * Differences from mc.c: absolute coordinates (no rotation normalisation), towers allowed in the
 * start, and the verdict is computed for EVERY start (all robots idle):
 *   start fails (a) iff a fair non-terminal SCC is reachable from it;
 *   start fails (b) iff for some node x not occupied at the start, a terminal state is reachable
 *                   through states that never occupy x.
 * Output: one line per sorted start "p0 p1 p2 p3 a b".
 * Usage: mcstart <table-file> ssync|async
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int n, ASYNC;
static unsigned char *tab;

static int dec_of(const int *pos, int i) {
  int s[4]; memcpy(s, pos, sizeof s);
  for (int a = 0; a < 4; a++) for (int b = a + 1; b < 4; b++) if (s[b] < s[a]) { int t = s[a]; s[a] = s[b]; s[b] = t; }
  long idx = (((long)s[0] * n + s[1]) * n + s[2]) * n + s[3];
  for (int k = 0; k < 4; k++) if (s[k] == pos[i]) return tab[idx * 4 + k];
  return 0;
}
typedef struct { int pos[4]; int pend[4]; } St;
static long enc(const St *s) {
  long x = 0; for (int i = 0; i < 4; i++) x = x * n + s->pos[i];
  long pc = 0; for (int i = 0; i < 4; i++) pc = pc * 3 + s->pend[i];
  return x * 81 + pc;
}
static void dec(long x, St *s) {
  long pc = x % 81; x /= 81;
  for (int i = 3; i >= 0; i--) { s->pos[i] = x % n; x /= n; }
  for (int i = 3; i >= 0; i--) { s->pend[i] = pc % 3; pc /= 3; }
}
static int terminal(const St *s) {
  for (int i = 0; i < 4; i++) if (s->pend[i] || dec_of(s->pos, i)) return 0;
  return 1;
}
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
    int opts[4][3], no[4];
    for (int i = 0; i < 4; i++) {
      no[i] = 0; opts[i][no[i]++] = -1;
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

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: mcstart table ssync|async\n"); return 1; }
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
  long NS = (long)n * n * n * n * 81;
  /* the state set: all states (SSYNC: pend = 0 only) */
  char *valid = calloc(NS, 1);
  for (long x = 0; x < NS; x++) { if (!ASYNC && x % 81) continue; valid[x] = 1; }
  /* forward CSR */
  long *off = calloc(NS + 1, sizeof(long));
  St buf[MAXS]; int lab[MAXS]; St s;
  for (long x = 0; x < NS; x++) { off[x + 1] = off[x]; if (!valid[x]) continue; dec(x, &s); off[x + 1] += succ(&s, buf, lab); }
  long M = off[NS];
  long *to = malloc(M * sizeof(long)); int *lb = malloc(M * sizeof(int));
  char *term = calloc(NS, 1);
  for (long x = 0; x < NS; x++) {
    if (!valid[x]) continue; dec(x, &s); term[x] = terminal(&s);
    int k = succ(&s, buf, lab);
    for (int j = 0; j < k; j++) { to[off[x] + j] = enc(&buf[j]); lb[off[x] + j] = lab[j]; }
  }
  /* reverse CSR */
  long *roff = calloc(NS + 1, sizeof(long)); long *rfr = malloc(M * sizeof(long));
  for (long e = 0; e < M; e++) roff[to[e] + 1]++;
  for (long x = 0; x < NS; x++) roff[x + 1] += roff[x];
  long *fill = malloc(NS * sizeof(long)); memcpy(fill, roff, NS * sizeof(long));
  for (long x = 0; x < NS; x++) for (long e = off[x]; e < off[x + 1]; e++) rfr[fill[to[e]]++] = x;
  /* Tarjan */
  long *idx = malloc(NS * sizeof(long)), *low = malloc(NS * sizeof(long)), *comp = malloc(NS * sizeof(long));
  char *onst = calloc(NS, 1);
  long *stk = malloc(NS * sizeof(long)), sp = 0, *cs = malloc(NS * sizeof(long)), *cpos = malloc(NS * sizeof(long)), csp = 0, cnt = 0;
  for (long x = 0; x < NS; x++) { idx[x] = -1; comp[x] = -1; }
  char *bad_a = calloc(NS, 1);
  long *mem = malloc(NS * sizeof(long));
  for (long r = 0; r < NS; r++) {
    if (!valid[r] || idx[r] >= 0) continue;
    cs[csp] = r; cpos[csp] = off[r]; csp++; idx[r] = low[r] = cnt++; stk[sp++] = r; onst[r] = 1;
    while (csp) {
      long v = cs[csp - 1];
      if (cpos[csp - 1] < off[v + 1]) {
        long w = to[cpos[csp - 1]++];
        if (idx[w] < 0) { idx[w] = low[w] = cnt++; stk[sp++] = w; onst[w] = 1; cs[csp] = w; cpos[csp] = off[w]; csp++; }
        else if (onst[w] && idx[w] < low[v]) low[v] = idx[w];
      } else {
        csp--;
        if (csp) { long u = cs[csp - 1]; if (low[v] < low[u]) low[u] = low[v]; }
        if (low[v] == idx[v]) {
          long cn = 0, y;
          do { y = stk[--sp]; onst[y] = 0; comp[y] = v; mem[cn++] = y; } while (y != v);
          int labs = 0, hasterm = 0;
          for (long q = 0; q < cn; q++) {
            long z = mem[q]; if (term[z]) { hasterm = 1; continue; }
            for (long e = off[z]; e < off[z + 1]; e++) if (comp[to[e]] == v) labs |= lb[e];
          }
          if (!hasterm && labs == 15) for (long q = 0; q < cn; q++) bad_a[mem[q]] = 1;
        }
      }
    }
  }
  /* backward closure of bad_a */
  long qh = 0, qt = 0;
  for (long x = 0; x < NS; x++) if (bad_a[x]) stk[qt++] = x;
  while (qh < qt) { long y = stk[qh++]; for (long e = roff[y]; e < roff[y + 1]; e++) { long z = rfr[e]; if (!bad_a[z]) { bad_a[z] = 1; stk[qt++] = z; } } }
  /* (b) per node x */
  char *bad_b = calloc(NS, 1); char *seen = malloc(NS);
  for (int xn = 0; xn < n; xn++) {
    memset(seen, 0, NS); qh = qt = 0;
    for (long x = 0; x < NS; x++) {
      if (!valid[x] || !term[x]) continue; dec(x, &s);
      int occ = 0; for (int i = 0; i < 4; i++) if (s.pos[i] == xn) occ = 1;
      if (!occ) { seen[x] = 1; stk[qt++] = x; }
    }
    while (qh < qt) {
      long y = stk[qh++];
      for (long e = roff[y]; e < roff[y + 1]; e++) {
        long z = rfr[e]; if (seen[z]) continue; dec(z, &s);
        int occ = 0; for (int i = 0; i < 4; i++) if (s.pos[i] == xn) occ = 1;
        if (!occ) { seen[z] = 1; stk[qt++] = z; }
      }
    }
    for (long x = 0; x < NS; x++) if (seen[x]) bad_b[x] = 1;
  }
  /* report every start (all idle) and check that labellings agree */
  int bad_label = 0;
  for (int a = 0; a < n; a++) for (int b = a; b < n; b++) for (int c = b; c < n; c++) for (int e = c; e < n; e++) {
    St s0 = {{a, b, c, e}, {0, 0, 0, 0}}; long x = enc(&s0);
    int perm[24][4], np = 0; int q[4] = {a, b, c, e};
    for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) for (int k = 0; k < 4; k++) for (int l = 0; l < 4; l++) {
      if (i == j || i == k || i == l || j == k || j == l || k == l) continue;
      perm[np][0] = q[i]; perm[np][1] = q[j]; perm[np][2] = q[k]; perm[np][3] = q[l]; np++;
    }
    for (int t = 0; t < np; t++) { St s1 = {{perm[t][0], perm[t][1], perm[t][2], perm[t][3]}, {0, 0, 0, 0}}; long y = enc(&s1);
      if (bad_a[y] != bad_a[x] || bad_b[y] != bad_b[x]) bad_label = 1; }
    printf("%d %d %d %d %d %d\n", a, b, c, e, bad_a[x], bad_b[x]);
  }
  if (bad_label) { fprintf(stderr, "LABELLING MISMATCH\n"); return 3; }
  return 0;
}
