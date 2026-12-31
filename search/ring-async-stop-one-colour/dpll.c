/* Stage 2 of proof/ring-async-stop-search-plan.md: lazy DPLL over one-colour rule tables
 * (phi = 1, counts view (l, o, r), stay-free: N/E on symmetric views, N/S/B on asymmetric ones),
 * with the exact count-level SSYNC oracle of plan Section 3.2 evaluated on PARTIAL tables
 * (plan Section 3.4).
 *
 * For a partial table P and a ring C_n, every start is classified:
 *   bad   - the adversary wins under P alone: only robots whose view is assigned a moving rule
 *           are ever activated; an occupied node whose view is unassigned counts as "enabled,
 *           never activated" (never a fairness hit); "terminal" needs every occupied view
 *           assigned N.  Sound for every completion of P (completions only add edges and hits).
 *   win   - not bad, and no configuration with an unassigned occupied view is reachable: the
 *           reachable subgraph is the same under every completion, so the start wins.
 *   open  - otherwise.
 * A ring is CLOSED if every start is bad, WON if some start wins, OPEN otherwise.
 * DFS: rings in cascade order (n = k+1 .. N, then 3 .. k); stop at the first CLOSED ring (leaf,
 * closed) or the first OPEN ring (branch on the unassigned view that occurs most often in the
 * non-bad configurations of that ring).  All rings WON: survivor (printed; with -stop the search
 * halts).  No backjumping (plain chronological DFS).
 *
 * usage:
 *   dpll dfs   K "rings" CPU_SECONDS [stop]   e.g.  dpll dfs 5 "6,7,8,9,10,11,12,13,3,4,5" 360
 *   dpll knuth K "rings" CPU_SECONDS SEED      Knuth random-probe estimate of tree size and cost
 *   dpll eval  K n TABLE                         per-start flags (a, b) for a full table string
 * TABLE: one letter per canonical view in the order of oracle.views(K).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <math.h>
#include <stdint.h>

#define MAXK 6
#define MAXN 16
#define MAXV 64
static int K, NV, vl[MAXV], vo[MAXV], vr[MAXV], vid[MAXK + 1][MAXK + 1][MAXK + 1], dom[MAXV];
static int val[MAXV]; /* -1 unassigned; 0 N; sym: 1 E; asym: 1 S, 2 B */

typedef struct {
  int n, NC; unsigned char *cnt; int *code2id; short *nv; signed char *dS;
} Ring;

static long ipow(long a, int b) { long r = 1; while (b--) r *= a; return r; }
static long code_of(const unsigned char *c, int n) {
  long code = 0, mul = 1;
  for (int x = 0; x < n; x++) for (int j = 0; j < c[x]; j++) { code += x * mul; mul *= n; }
  return code;
}
static unsigned char RC[MAXN]; static Ring *RR;
static void rec_cfg(int i, int r) {
  int n = RR->n;
  if (i == n - 1) { RC[i] = r; memcpy(RR->cnt + (long)RR->NC * n, RC, n); RR->code2id[code_of(RC, n)] = RR->NC; RR->NC++; return; }
  for (int v = 0; v <= r; v++) { RC[i] = v; rec_cfg(i + 1, r - v); }
}
static void build_ring(Ring *R, int n) {
  R->n = n; long cap = 1; /* C(n+K-1, K) */
  for (int i = 1; i <= K; i++) cap = cap * (n + K - i) / i;
  R->NC = 0; R->cnt = malloc(cap * n); R->code2id = malloc(ipow(n, K) * sizeof(int));
  memset(RC, 0, sizeof RC); RR = R; rec_cfg(0, K);
  if (R->NC != cap) { fprintf(stderr, "config count\n"); exit(1); }
  R->nv = malloc((long)R->NC * n * sizeof(short)); R->dS = malloc((long)R->NC * n);
  for (int i = 0; i < R->NC; i++) {
    unsigned char *cc = R->cnt + (long)i * n;
    for (int y = 0; y < n; y++) {
      int m = cc[y], l = cc[(y + n - 1) % n], r = cc[(y + 1) % n];
      if (!m) { R->nv[i * n + y] = -1; R->dS[i * n + y] = 0; continue; }
      R->nv[i * n + y] = vid[l < r ? l : r][m][l < r ? r : l];
      R->dS[i * n + y] = l < r ? -1 : l > r ? 1 : 0;
    }
  }
}

/* ---- per-call graph buffers ---- */
static long ECAP = 0, M; static int *off, *to, *rof, *rfr, *fillb; static uint32_t *emask;
static char *term, *hasU, *bad, *badb, *undet, *seen, *onst;
static uint32_t *dismask; static int *idx, *low, *stk, *cs, *cpos, *mem, *compof, *queue;
static int BUFN = 0;
static void ensure(int NC) {
  if (NC <= BUFN) return; BUFN = NC;
  off = realloc(off, (NC + 1) * sizeof(int)); rof = realloc(rof, (NC + 1) * sizeof(int)); fillb = realloc(fillb, (NC + 1) * sizeof(int));
  term = realloc(term, NC); hasU = realloc(hasU, NC); bad = realloc(bad, NC); badb = realloc(badb, NC); undet = realloc(undet, NC);
  seen = realloc(seen, NC); onst = realloc(onst, NC); dismask = realloc(dismask, NC * sizeof(uint32_t));
  idx = realloc(idx, NC * sizeof(int)); low = realloc(low, NC * sizeof(int)); stk = realloc(stk, NC * sizeof(int));
  cs = realloc(cs, NC * sizeof(int)); cpos = realloc(cpos, NC * sizeof(int)); mem = realloc(mem, NC * sizeof(int));
  compof = realloc(compof, NC * sizeof(int)); queue = realloc(queue, NC * sizeof(int));
}
static void push_edge(int t, uint32_t m) {
  if (M >= ECAP) { ECAP = ECAP ? 2 * ECAP : 1 << 16; to = realloc(to, ECAP * sizeof(int)); emask = realloc(emask, ECAP * sizeof(uint32_t)); }
  to[M] = t; emask[M] = m; M++;
}
/* successor enumeration */
static int nmov, movx[MAXN], movm[MAXN], movk[MAXN], movt[MAXN];
static unsigned char cur[MAXN];
static Ring *CR;
static void enum_succ(int i, uint32_t mask) {
  if (i == nmov) { if (mask) push_edge(CR->code2id[code_of(cur, CR->n)], mask); return; }
  int x = movx[i], m = movm[i], n = CR->n, L = (x + n - 1) % n, Rr = (x + 1) % n;
  for (int j = 0; j <= m; j++) {
    uint32_t mk = j ? mask | (1u << x) : mask;
    if (movk[i] == 1) { /* either */
      for (int left = 0; left <= j; left++) {
        cur[x] -= j; cur[L] += left; cur[Rr] += j - left;
        enum_succ(i + 1, mk);
        cur[x] += j; cur[L] -= left; cur[Rr] -= j - left;
      }
    } else {
      int t = movt[i]; cur[x] -= j; cur[t] += j; enum_succ(i + 1, mk); cur[x] += j; cur[t] -= j;
    }
  }
}

enum { CLOSED = 0, WON = 1, OPEN = 2 };
static long long n_ab[3]; /* diagnostics for eval */
/* evaluate ring under val[]; returns status; for OPEN fills *branchv */
static int eval_ring(Ring *R, int *branchv) {
  int n = R->n, NC = R->NC; ensure(NC); CR = R; M = 0;
  uint32_t full = (n == 32) ? 0xffffffffu : ((1u << n) - 1);
  for (int c = 0; c < NC; c++) {
    off[c] = (int)M; unsigned char *cc = R->cnt + (long)c * n;
    int allN = 1, U = 0; uint32_t dm = 0; nmov = 0;
    for (int x = 0; x < n; x++) {
      int v = R->nv[c * n + x];
      if (v < 0) { dm |= 1u << x; continue; }
      int a = val[v];
      if (a < 0) { U = 1; allN = 0; continue; }
      if (a == 0) { dm |= 1u << x; continue; }
      allN = 0; movx[nmov] = x; movm[nmov] = cc[x];
      if (vl[v] == vr[v]) movk[nmov] = 1;
      else { movk[nmov] = 0; int dS = R->dS[c * n + x]; int d = (a == 1) ? dS : -dS; movt[nmov] = (x + d + n) % n; }
      nmov++;
    }
    term[c] = allN; hasU[c] = U; dismask[c] = dm;
    if (nmov) { memcpy(cur, cc, n); enum_succ(0, 0); }
  }
  off[NC] = (int)M;
  /* reverse CSR */
  memset(rof, 0, (NC + 1) * sizeof(int));
  for (long e = 0; e < M; e++) rof[to[e] + 1]++;
  for (int c = 0; c < NC; c++) rof[c + 1] += rof[c];
  static long RCAP = 0; if (M > RCAP) { RCAP = M + (M >> 1) + 1024; rfr = realloc(rfr, RCAP * sizeof(int)); }
  memcpy(fillb, rof, NC * sizeof(int));
  for (int c = 0; c < NC; c++) for (int e = off[c]; e < off[c + 1]; e++) rfr[fillb[to[e]]++] = c;
  /* Tarjan: fair non-trivial SCCs */
  memset(bad, 0, NC); memset(onst, 0, NC);
  for (int c = 0; c < NC; c++) { idx[c] = -1; compof[c] = -1; }
  int cnt = 0, sp = 0, csp = 0;
  for (int r = 0; r < NC; r++) {
    if (idx[r] >= 0) continue;
    cs[csp] = r; cpos[csp] = off[r]; csp++; idx[r] = low[r] = cnt++; stk[sp++] = r; onst[r] = 1;
    while (csp) {
      int v = cs[csp - 1];
      if (cpos[csp - 1] < off[v + 1]) {
        int w = to[cpos[csp - 1]++];
        if (idx[w] < 0) { idx[w] = low[w] = cnt++; stk[sp++] = w; onst[w] = 1; cs[csp] = w; cpos[csp] = off[w]; csp++; }
        else if (onst[w] && idx[w] < low[v]) low[v] = idx[w];
      } else {
        csp--;
        if (csp) { int u = cs[csp - 1]; if (low[v] < low[u]) low[u] = low[v]; }
        if (low[v] == idx[v]) {
          int cn = 0, y;
          do { y = stk[--sp]; onst[y] = 0; compof[y] = v; mem[cn++] = y; } while (y != v);
          uint32_t hit = 0; int internal = 0;
          for (int q = 0; q < cn; q++) {
            int z = mem[q]; hit |= dismask[z];
            for (int e = off[z]; e < off[z + 1]; e++) if (compof[to[e]] == v) { internal = 1; hit |= emask[e]; }
          }
          if (internal && hit == full) for (int q = 0; q < cn; q++) bad[mem[q]] = 1;
        }
      }
    }
  }
  int qh = 0, qt = 0;
  for (int c = 0; c < NC; c++) if (bad[c]) queue[qt++] = c;
  while (qh < qt) { int y = queue[qh++]; for (int e = rof[y]; e < rof[y + 1]; e++) { int z = rfr[e]; if (!bad[z]) { bad[z] = 1; queue[qt++] = z; } } }
  /* (b) early stop */
  memset(badb, 0, NC);
  for (int x = 0; x < n; x++) {
    memset(seen, 0, NC); qh = qt = 0;
    for (int c = 0; c < NC; c++) if (term[c] && R->cnt[(long)c * n + x] == 0) { seen[c] = 1; queue[qt++] = c; }
    while (qh < qt) { int y = queue[qh++]; for (int e = rof[y]; e < rof[y + 1]; e++) { int z = rfr[e]; if (!seen[z] && R->cnt[(long)z * n + x] == 0) { seen[z] = 1; queue[qt++] = z; } } }
    for (int c = 0; c < NC; c++) if (seen[c]) badb[c] = 1;
  }
  int nbad = 0;
  for (int c = 0; c < NC; c++) { if (badb[c] && !bad[c]) bad[c] = 2; else if (badb[c]) bad[c] = 3; if (bad[c]) nbad++; }
  /* bad: 0 none, 1 (a) only, 2 (b) only, 3 both */
  if (nbad == NC) return CLOSED;
  /* undetermined: backward closure of hasU */
  memset(undet, 0, NC); qh = qt = 0;
  for (int c = 0; c < NC; c++) if (hasU[c]) { undet[c] = 1; queue[qt++] = c; }
  while (qh < qt) { int y = queue[qh++]; for (int e = rof[y]; e < rof[y + 1]; e++) { int z = rfr[e]; if (!undet[z]) { undet[z] = 1; queue[qt++] = z; } } }
  for (int c = 0; c < NC; c++) if (!bad[c] && !undet[c]) return WON;
  if (branchv) {
    int freq[MAXV]; memset(freq, 0, sizeof freq);
    for (int c = 0; c < NC; c++) if (!bad[c] && hasU[c])
      for (int x = 0; x < n; x++) { int v = R->nv[c * n + x]; if (v >= 0 && val[v] < 0) freq[v]++; }
    int best = -1; for (int v = 0; v < NV; v++) if (val[v] < 0 && freq[v] > 0 && (best < 0 || freq[v] > freq[best])) best = v;
    *branchv = best;
  }
  return OPEN;
}

static Ring rings[40]; static int NR;
static double cpu(void) { return (double)clock() / CLOCKS_PER_SEC; }
static char letter(int v, int a) { if (a < 0) return '.'; if (a == 0) return 'N'; if (vl[v] == vr[v]) return 'E'; return a == 1 ? 'S' : 'B'; }
static void print_table(FILE *f) { for (int v = 0; v < NV; v++) fputc(letter(v, val[v]), f); }

/* returns: 0 closed leaf, 1 survivor, 2 open (branchv set). killring set for closed */
static int node_status(int *branchv, int *killring) {
  for (int i = 0; i < NR; i++) {
    int bv = -1; int s = eval_ring(&rings[i], &bv);
    if (s == CLOSED) { *killring = rings[i].n; return 0; }
    if (s == OPEN) { *branchv = bv; return 2; }
  }
  return 1;
}

static double LIMIT, closed_w = 0, surv_w = 0; static long long nodes = 0, leaves = 0, nsurv = 0;
static long long killhist[MAXN + 1]; static int STOP = 0, timeout = 0, maxdepth = 0;
static double lastlog = 0;
static void dfs(double w, int depth) {
  if (timeout) return;
  if (cpu() > LIMIT) { timeout = 1; return; }
  nodes++; if (depth > maxdepth) maxdepth = depth;
  int bv = -1, kr = 0; int s = node_status(&bv, &kr);
  if (s == 0) { closed_w += w; leaves++; killhist[kr]++; }
  else if (s == 1) {
    surv_w += w; nsurv++; printf("SURVIVOR weight %.3g table ", w); print_table(stdout); printf("\n"); fflush(stdout);
    if (STOP) timeout = 2;
  } else {
    if (bv < 0) { fprintf(stderr, "no branch view\n"); exit(1); }
    for (int a = 0; a < dom[bv] && !timeout; a++) { val[bv] = a; dfs(w / dom[bv], depth + 1); }
    val[bv] = -1;
  }
  if (cpu() - lastlog > 30) {
    lastlog = cpu();
    printf("[%.0fs] nodes %lld leaves %lld closed %.6g surv %.3g maxdepth %d\n", cpu(), nodes, leaves, closed_w, surv_w, maxdepth); fflush(stdout);
  }
}

static void init_views(int k) {
  K = k; NV = 0; memset(vid, -1, sizeof vid);
  for (int o = 1; o <= K; o++) for (int a = 0; a <= K - o; a++) for (int b = a; b <= K - o - a; b++) {
    vl[NV] = a; vo[NV] = o; vr[NV] = b; vid[a][o][b] = NV; dom[NV] = (a == b) ? 2 : 3; NV++;
  }
}
static void parse_rings(const char *s) {
  NR = 0; char buf[256]; strncpy(buf, s, 255); buf[255] = 0;
  for (char *t = strtok(buf, ","); t; t = strtok(NULL, ",")) build_ring(&rings[NR++], atoi(t));
}

int main(int argc, char **argv) {
  if (argc < 4) { fprintf(stderr, "usage: see source\n"); return 1; }
  init_views(atoi(argv[2]));
  for (int v = 0; v < NV; v++) val[v] = -1;
  if (!strcmp(argv[1], "eval")) {
    int n = atoi(argv[3]); const char *T = argv[4]; Ring R; build_ring(&R, n);
    for (int v = 0; v < NV; v++) { char ch = T[v]; val[v] = ch == 'N' ? 0 : (ch == 'E' || ch == 'S') ? 1 : 2; }
    int s = eval_ring(&R, NULL); (void)s;
    for (int c = 0; c < R.NC; c++) { for (int x = 0; x < n; x++) printf("%d", R.cnt[(long)c * n + x]); printf(" %d %d\n", bad[c] & 1, (bad[c] >> 1) & 1); }
    return 0;
  }
  parse_rings(argv[3]); LIMIT = atof(argv[4]);
  if (!strcmp(argv[1], "dfs")) {
    STOP = argc > 5 && !strcmp(argv[5], "stop");
    double t0 = cpu();
    dfs(1.0, 0);
    double dt = cpu() - t0;
    printf("RESULT K=%d rings=%s status=%s cpu=%.1fs nodes=%lld closed_leaves=%lld survivors=%lld closed_fraction=%.9g survivor_fraction=%.9g maxdepth=%d\n",
           K, argv[3], timeout == 1 ? "TIMEOUT" : timeout == 2 ? "STOPPED_AT_SURVIVOR" : "COMPLETE", dt, nodes, leaves, nsurv, closed_w, surv_w, maxdepth);
    printf("kill rings:"); for (int i = 0; i <= MAXN; i++) if (killhist[i]) printf(" C_%d:%lld", i, killhist[i]); printf("\n");
    if (timeout == 1 && closed_w > 0) printf("extrapolation (cpu / closed fraction): %.3g CPU-s = %.3g CPU-h\n", dt / closed_w, dt / closed_w / 3600);
    return 0;
  }
  if (!strcmp(argv[1], "knuth")) {
    srand(atoi(argv[5])); long probes = 0; double sumN = 0, sumC = 0, sumN2 = 0, sumC2 = 0; double t0 = cpu();
    long depthsum = 0;
    while (cpu() - t0 < LIMIT) {
      for (int v = 0; v < NV; v++) val[v] = -1;
      double mult = 1, estN = 0, estC = 0; int depth = 0;
      for (;;) {
        double a0 = cpu(); int bv = -1, kr = 0; int s = node_status(&bv, &kr); double dc = cpu() - a0;
        estN += mult; estC += mult * dc;
        if (s != 2) break;
        val[bv] = rand() % dom[bv]; mult *= dom[bv]; depth++;
      }
      depthsum += depth;
      probes++; sumN += estN; sumC += estC; sumN2 += estN * estN; sumC2 += estC * estC;
    }
    double mN = sumN / probes, mC = sumC / probes;
    double sdN = sqrt(fmax(0, sumN2 / probes - mN * mN) / probes), sdC = sqrt(fmax(0, sumC2 / probes - mC * mC) / probes);
    printf("KNUTH K=%d rings=%s probes=%ld mean_depth=%.2f est_nodes=%.4g (+-%.2g s.e.) est_cpu=%.4g s = %.3g h (+-%.2g h s.e.)\n",
           K, argv[3], probes, (double)depthsum / probes, mN, sdN, mC, mC / 3600, sdC / 3600);
    return 0;
  }
  return 1;
}
