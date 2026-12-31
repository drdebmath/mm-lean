/* Three luminous robots with c colours (c <= 3), FSYNC, visibility 1, at most one crash, ring of n
   nodes. Does some algorithm + initial configuration explore perpetually against every adversary?

   Model (Ooshita et al., OPODIS 2024). A robot sees its own colour and, on its own node and its
   two neighbours, the multiset of colours (own node includes itself). Views are taken up to
   reflection; if both orientations give the same view the view is symmetric and the adversary
   chooses the direction of a move. An action is (new colour, move in {stay, first, second}),
   'first' being the side that is smaller in the canonical comparison. A robot may crash at the
   start of a round (no colour change, no move) or after Compute (new colour, no move); at most one
   crash in total; a crashed robot is seen like any other robot.

   Search: depth-first over the views that actually occur; a partial table is rejected as soon as the
   adversary has a cycle avoiding some node among states already fully expanded (a crashed robot on
   x counts as visiting x).

   usage: lum3 n colours [maxnodes]  -> tries every initial configuration (up to rotation and reflection)
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int n, C;
#define R 3
/* multiset of colours on a node: counts per colour, encoded base (R+1) */
static int ms_code(const int *cnt) { int v = 0; for (int k = 0; k < C; k++) v = v * (R + 1) + cnt[k]; return v; }

/* view key: own colour, own multiset, (L, R) canonical: first = min(L,R) */
#define MAXV 4096
static int nview; static int vkey[MAXV][4];
static int find_view(int own, int m0, int a, int b) {
  for (int i = 0; i < nview; i++) if (vkey[i][0] == own && vkey[i][1] == m0 && vkey[i][2] == a && vkey[i][3] == b) return i;
  vkey[nview][0] = own; vkey[nview][1] = m0; vkey[nview][2] = a; vkey[nview][3] = b; return nview++;
}
static int act[MAXV];   /* -1 undefined; else colour*3 + move (0 stay, 1 first, 2 second) */

/* state: pos[3], col[3], crashed (0..2 or 3 = none) */
typedef struct { unsigned char p[3], c[3], cr; } St;
static int key(const St *s) {
  int k = 0;
  for (int i = 0; i < 3; i++) k = (k * n + s->p[i]) * C + s->c[i];
  return k * 4 + s->cr;
}
static int NKEY;
static int *seen_id; static St *states; static int nst;
static int *succ_start, *succ; static int nsucc, capsucc;
static char *expanded;

static void view_of(const St *s, int i, int *vid, int *firstdir, int *sym) {
  int x = s->p[i];
  int cl[R + 1] = {0}, c0[R + 1] = {0}, cr[R + 1] = {0};
  for (int j = 0; j < 3; j++) {
    if (s->p[j] == x) c0[s->c[j]]++;
    else if (s->p[j] == (x + n - 1) % n) cl[s->c[j]]++;
    else if (s->p[j] == (x + 1) % n) cr[s->c[j]]++;
  }
  int L = ms_code(cl), M = ms_code(c0), Rr = ms_code(cr);
  int a = L < Rr ? L : Rr, b = L < Rr ? Rr : L;
  *vid = find_view(s->c[i], M, a, b);
  *sym = (L == Rr);
  *firstdir = (L <= Rr) ? -1 : +1;   /* direction of the 'first' (smaller) side */
}

/* returns -1 if ok (successors appended), or view id that is undefined */
static int expand(int sid) {
  St s = states[sid];
  int opts_c[3][2], opts_p[3][2], nopt[3], newc[3];
  for (int i = 0; i < 3; i++) {
    if (s.cr == i) { opts_c[i][0] = s.c[i]; opts_p[i][0] = s.p[i]; nopt[i] = 1; newc[i] = s.c[i]; continue; }
    int v, fd, sym; view_of(&s, i, &v, &fd, &sym);
    if (act[v] < 0) return v;
    int nc = act[v] / 3, mv = act[v] % 3; newc[i] = nc;
    int x = s.p[i];
    if (mv == 0) { opts_p[i][0] = x; nopt[i] = 1; }
    else if (sym) { opts_p[i][0] = (x + n - 1) % n; opts_p[i][1] = (x + 1) % n; nopt[i] = 2; }
    else { int d = (mv == 1) ? fd : -fd; opts_p[i][0] = (x + n + d) % n; nopt[i] = 1; }
    for (int k = 0; k < nopt[i]; k++) opts_c[i][k] = nc;
  }
  /* crash choices: none; robot j crashes before compute (keeps colour) or after compute (new colour) */
  int choices = 1 + ((s.cr == 3 && !getenv("NOCRASH")) ? 6 : 0);
  succ_start[sid] = nsucc;
  for (int ch = 0; ch < choices; ch++) {
    int j = -1, after = 0;
    if (ch > 0) { j = (ch - 1) / 2; after = (ch - 1) % 2; }
    int idx[3] = {0, 0, 0};
    while (1) {
      St t; t.cr = s.cr;
      for (int i = 0; i < 3; i++) {
        if (i == j) { t.p[i] = s.p[i]; t.c[i] = after ? newc[i] : s.c[i]; t.cr = i; continue; }
        t.p[i] = opts_p[i][idx[i]]; t.c[i] = opts_c[i][idx[i]];
      }
      int k = key(&t);
      int tid = seen_id[k];
      if (tid < 0) { tid = nst; seen_id[k] = nst; states[nst++] = t; expanded[tid] = 0; }
      if (nsucc >= capsucc) { capsucc *= 2; succ = realloc(succ, sizeof(int) * capsucc); }
      succ[nsucc++] = tid;
      int i = 0;
      while (i < 3) { if (i != j && idx[i] + 1 < nopt[i]) { idx[i]++; break; } idx[i] = 0; i++; }
      if (i == 3) break;
    }
  }
  return -1;
}

/* explore from start; returns -2 adversary wins (cycle avoiding a node among expanded states),
   -1 all expanded and no such cycle (algorithm wins), or the undefined view id. */
static int *queue, *alive, *outd, *succ_end;
static int explore(const St *start) {
  for (int i = 0; i < nst; i++) seen_id[key(&states[i])] = -1;
  nst = 0; nsucc = 0;
  int k = key(start); seen_id[k] = 0; states[nst++] = *start; expanded[0] = 0;
  int need = -1;
  for (int sid = 0; sid < nst; sid++) {
    int v = expand(sid);
    if (v >= 0) { if (need < 0) need = v; expanded[sid] = 0; succ_start[sid] = succ_end[sid] = 0; continue; }
    expanded[sid] = 1; succ_end[sid] = nsucc;
  }
  /* adversary: cycle inside expanded states avoiding x */
  for (int x = 0; x < n; x++) {
    int qh = 0, qt = 0;
    for (int s = 0; s < nst; s++) {
      alive[s] = expanded[s];
      if (alive[s]) for (int i = 0; i < 3; i++) if (states[s].p[i] == x) alive[s] = 0;
    }
    /* iterate: remove states with no alive successor (repeat until stable; small graphs) */
    int changed = 1;
    while (changed) {
      changed = 0;
      for (int s = 0; s < nst; s++) if (alive[s]) {
        int ok = 0;
        for (int e = succ_start[s]; e < succ_end[s]; e++) if (alive[succ[e]]) { ok = 1; break; }
        if (!ok) { alive[s] = 0; changed = 1; }
      }
    }
    for (int s = 0; s < nst; s++) if (alive[s]) return -2;
  }
  (void)queue; (void)outd;
  return need;
}

static long nodes, maxnodes; static int seed;
static int search(const St *start, int depth) {
  if (++nodes > maxnodes) return -1;
  int r = explore(start);
  if (r == -2) return 0;
  if (r == -1) return 1;
  int v = r;
  int moves = (vkey[v][2] == vkey[v][3]) ? 2 : 3;
  int opts[9], no = 0;
  for (int nc = 0; nc < C; nc++) for (int mv = 0; mv < moves; mv++) opts[no++] = nc * 3 + mv;
  if (seed) for (int i = no - 1; i > 0; i--) { int j = rand() % (i + 1); int t = opts[i]; opts[i] = opts[j]; opts[j] = t; }
  for (int k = 0; k < no; k++) {
    act[v] = opts[k];
    int res = search(start, depth + 1);
    if (res != 0) return res;
  }
  act[v] = -1;
  return 0;
}

int main(int argc, char **argv) {
  n = atoi(argv[1]); C = atoi(argv[2]); maxnodes = argc > 3 ? atol(argv[3]) : 2000000;
  seed = argc > 4 ? atoi(argv[4]) : 0; int restarts = argc > 5 ? atoi(argv[5]) : 1; srand(seed);
  NKEY = 1; for (int i = 0; i < 3; i++) NKEY *= n * C; NKEY *= 4;
  seen_id = malloc(sizeof(int) * NKEY); for (int i = 0; i < NKEY; i++) seen_id[i] = -1;
  states = malloc(sizeof(St) * NKEY); expanded = malloc(NKEY);
  succ_start = malloc(sizeof(int) * NKEY); succ_end = malloc(sizeof(int) * NKEY);
  capsucc = 1 << 20; succ = malloc(sizeof(int) * capsucc);
  queue = malloc(sizeof(int) * NKEY); alive = malloc(sizeof(int) * NKEY); outd = malloc(sizeof(int) * NKEY);
  int found = 0, unknown = 0, total = 0;
  /* initial configurations: robot 0 on node 0; positions of 1, 2 anywhere; colours anywhere.
     (robots are interchangeable, so take p1 <= p2 among same-colour ties loosely; fine for a search) */
  for (int p1 = 0; p1 < n; p1++) for (int p2 = p1; p2 < n; p2++)
  for (int c0 = 0; c0 < C; c0++) for (int c1 = 0; c1 < C; c1++) for (int c2 = 0; c2 < C; c2++) {
    if (getenv("START")) { int a,b,x,y,z; sscanf(getenv("START"), "%d,%d,%d,%d,%d", &a,&b,&x,&y,&z); if (a!=p1||b!=p2||x!=c0||y!=c1||z!=c2) continue; }
    St s = {{0, p1, p2}, {c0, c1, c2}, 3};
    total++;
    int r = 0;
    for (int rep = 0; rep < restarts && r != 1; rep++) {
      nview = 0; for (int i = 0; i < MAXV; i++) act[i] = -1;
      nodes = 0;
      r = search(&s, 0);
      if (r == 0) break;          /* exhausted: impossible from this start */
    }
    if (r == 1) {
      found++;
      printf("ALGORITHM for start p=(0,%d,%d) c=(%d,%d,%d), %d views defined:\n", p1, p2, c0, c1, c2, nview);
      for (int v = 0; v < nview; v++) if (act[v] >= 0)
        printf("  own %d node %d sides (%d,%d) -> colour %d move %s\n", vkey[v][0], vkey[v][1], vkey[v][2], vkey[v][3],
               act[v] / 3, (const char *[]){"stay", "first", "second"}[act[v] % 3]);
      fflush(stdout);
      return 0;
    }
    if (r < 0) unknown++;
    fprintf(stderr, "start p=(0,%d,%d) c=(%d,%d,%d): %s after %ld nodes\n", p1, p2, c0, c1, c2, r < 0 ? "LIMIT" : "impossible", nodes);
  }
  printf("n=%d colours=%d: starts %d, solved %d, search limit hit %d, all others impossible\n", n, C, total, found, unknown);
  return 0;
}
