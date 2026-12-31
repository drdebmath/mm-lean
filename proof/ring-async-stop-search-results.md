# Search results: one colour, terminating ring exploration under SSYNC (`OneColourGap`, k = 4, 5)

Date: 6 November 2026. Plan: `proof/ring-async-stop-search-plan.md` (commit 156a5c4). Approved
by the user on 6 November 2026: Stages 0, 1, 2 and 4, about 20–25 CPU-minutes on one core, with
Stage 2's `k = 5` pilot capped at 10 CPU-minutes. Stage 3 (full `k = 5`) is **not** approved, and
it was not run. Code and logs: `search/ring-async-stop-one-colour/` (`logs/` holds every output
quoted below).

**Summary.**
* **k = 4 is ruled out under SSYNC.** All 139,968 stay-free one-colour rule tables for four
  robots fail on `C_5` or `C_6`: on that ring, from **every** start (towers allowed), some fair
  SSYNC execution either never terminates or terminates before visiting some node. 810 tables
  survive `C_5`, and all of them die on `C_6` by an early stop. Two independent implementations
  agree (the Python enumeration and the C DPLL). This is a computer result. Section 4 states
  exactly what it establishes.
* **k = 5 pilot.** The pilot ran for 420 CPU-s plus 150 CPU-s of random probes. It found no
  survivor. It closed 5.8 % of the table space, and the closures came only on `C_6` and `C_7`.
  The full `k = 5` run extrapolates to **about 1–2 CPU-hours** on one core (DFS rate: 2.0 h;
  Knuth estimator: 0.9 h). That is below the plan's 4 CPU-h cap.
* **Weaker adversaries suffice for k = 4.** The **centralised** adversary (one robot per step)
  alone kills every `k = 4` table, by `C_6`. So does the adversary that moves at most one robot
  per node.
* No survivor appeared, so Stage 5 was not triggered.

Total CPU used: about **14.2 CPU-minutes**, on one core, with no parallelism (table in
Section 6).

## 1. The model searched

The model is the one in `proof/ring-async-stop-search-plan.md` §1, read off
`Papers/Ooshita2022Ring.lean`:
* one colour, visibility `φ = 1`, exact multiplicity, so a view is a triple of counts
  `(l, o, r)`;
* tables obey `WellDefined`;
* a start is any count vector on `C_n`, towers included;
* the scheduler is fair SSYNC (`Execution`): any non-empty set of robots is active at each
  step, the scheduler picks the side of an `either` move per robot, and every robot is active
  infinitely often;
* success is `ExploresTerminating`: every node is visited, and from some time on `NoEnabled`
  holds.

The w.l.o.g. reductions W1 (`stay` → none) and W2 (asymmetric `either` → toward the smaller
side) leave the stay-free tables, `{N, E}` on symmetric views and `{N, S, B}` on asymmetric
ones: 139,968 tables for `k = 4` and 8.2 × 10^8 for `k = 5`.

A table **fails on `C_n`** if no start on `C_n` wins. The count-level oracle decides this
exactly (plan §3.2–§3.3). Every start fails by:
* (a), a reachable fair non-terminal SCC (a livelock), or
* (b), a terminal configuration reached without ever occupying some node (an early stop).

## 2. Stage 0: validation (≈ 0.6 CPU-min)

Files: `oracle.py` (the count-level oracle of `proto.py`, generalised) and `mcstart.c`.

`oracle.py` adds:
* the rule kinds `Y` (stay) and `X` (asymmetric either), used only for the W1/W2 tests;
* the restricted adversaries `central` and `pernode`;
* per-start flags (a) and (b).

`mcstart.c` is a **labelled** per-start checker derived from `search/ring-odd-async/mc.c`. It
has the same step semantics, fairness ("every robot does a full cycle inside the SCC") and table
format. It uses absolute coordinates, allows towers in the start, and returns a verdict for every
start.

Command: `.venv/bin/python stage0.py 1 200` (log: `logs/stage0.txt`).

| check | size | result |
|---|---|---|
| oracle vs labelled `mcstart`, SSYNC, both flags (a), (b) per start | 220 tables (200 random, 20 with a winning start on `C_5`) × `n = 5..8`: **161,920 starts** | **0 mismatches**: 100 winning starts, 8,262 (a) only, 44,368 (b) only, 109,190 both |
| `mcstart` vs the original `mc.c` (towerless starts; liveness and exploration verdicts) | SSYNC: 880 (table, ring) pairs; ASYNC: the 80 selected tables × `n = 5..7` | **0 mismatches** |
| all 24 labellings of every start give the same verdict (`mcstart`) | every run | no mismatch |
| ASYNC winning starts ⊆ SSYNC winning starts (`mcstart`) | as above | holds (100 = 100) |
| W1/W2: the reduced table never loses a winning start (oracle) | 150 random tables with `Y`/`X`, `n = 5..7`, 60,900 starts | **0 lost** |
| tables with asymmetric `X`: oracle vs `mcstart` (decision 3) | 150 tables, `n = 5, 6` | **0 mismatches** |

CPU: 14.1 s user + 3.8 s sys, including the C children.

## 3. Stage 1: all k = 4 tables (1.7 CPU-min)

Command: `.venv/bin/python stage1.py ssync logs/stage1_k4_ssync.tsv` (gzipped afterwards). It gives one line per
table: the first ring with no winning start, and the kind of failure on that ring.

The cascade was `n = 5, 6, …, 12`, then `3, 4`. CPU: **102.4 s**.

| killed on | kind | tables |
|---|---|---|
| `C_5` | every start fails by early stop (b) | 97,370 |
| `C_5` | every start fails by livelock (a) | 10,336 |
| `C_5` | mixed | 31,452 |
| `C_6` | (b) | 810 |
| survivors | — | **0** |

Rings 7–12 and 3–4 were never needed.

**The 810 tables that survive `C_5`** (`mine.py`, `logs/stage4_mining.txt`):
* All of them have `0(1)0 → N`, `0(1)1 → N`, `0(1)2 → S`, `0(2)1 → N` and `1(2)1 → N`.
* All of them win on `C_5` from one start only, up to symmetry: `[0,0,1,2,1]`, a tower of two
  with one robot on each side. The two side robots step away from the tower, and that covers
  `C_5`.
* On `C_6` every start of every such table stops early.

## 4. What is established for k = 4

**Computer result (SSYNC, `k = 4`).** Take any well-defined one-colour rule table (`Fin 1`
colours, `φ = 1`, `View`/`act` as in `Papers/Ooshita2022Ring.lean`) for a team of 4 robots. Then
on `C_5` or on `C_6`, for every start `c` (towers allowed), some fair SSYNC `Execution` from `c`
is not `ExploresTerminating`.

So no 4-robot one-colour `RingAlgo` explores every ring and terminates under SSYNC. Since every
SSYNC execution is an ASYNC one (`Execution.toAsync`), none does so under ASYNC either. In other
words, **`OneColourGapSSYNC`, and hence `OneColourGap`, holds for team size 4**, as a computer
result.

**Soundness argument**, the chain from the enumeration to the statement:
1. **W1/W2** (plan §1). Each is a one-line simulation argument, and each was unit-tested in
   Stage 0. The original table's executions are among those of the reduced table, or coincide
   with them. So a solving table would give a solving stay-free table.
2. **Count-level exactness** (plan §3.3).
   * *Labelled fair failure ⇒ count-level certificate.* The edges used infinitely often form an
     SCC that is fair per node.
   * *Count-level certificate ⇒ labelled fair failure.* Repeat a closed walk through the SCC.
     Activate every disabled robot at every step. At each node, pick the least recently
     activated robots. A robot activated only finitely often would sit on a node that is
     occupied throughout the walk. It would be disabled somewhere (and then activated), or
     passed over by LRU infinitely often, which is impossible.
   * The early-stop branch (b) is a finite path to a configuration with `NoEnabled`. Such a
     configuration is frozen, so it extends to a fair execution by activating everyone forever.
   * Stage 0 cross-checks this abstraction against a labelled checker on 161,920 starts.
3. **The enumeration.** Two independent implementations agree:
   * Python, `stage1.py`, full tables;
   * C, `dpll.c`, partial tables. Validation:
     - per start, the C oracle matches `oracle.classify` on 63,080 starts (`k = 4, 5`; 80
       tables; `logs/stage2_validate_c.txt`);
     - on the ring list `{5}`, the DPLL's 315 partial survivors expand to exactly the 810
       `C_5` survivors of Stage 1;
     - on the full cascade, the DPLL closes 100 % of the space, with 0 survivors and closures on
       `C_5` and `C_6` only.

**Caveats.**
* Steps 1 and 2 are argued on paper (plan §1, §3.3), not in Lean.
* The checkers are unverified programs. They are cross-checked against each other, and against
  `mc.c` (written earlier, for a different purpose).
* The result covers `k = 4` only. `OneColourGap` quantifies over every `k ≥ 4`, so the row
  `optimal_colours_ring_async_stop` stays **STATED ONLY**.

**Lean feasibility.** The smallest certificate in hand is the DPLL tree for `k = 4`:
* 74,918 nodes and 40,134 closed leaves (39,504 on `C_5`, 630 on `C_6`), depth at most 13;
* each leaf needs, for every start (70 on `C_5`, 126 on `C_6`), either a reachable fair SCC or a
  path to an early stop, under a partial table;
* stored as a ranked "bad set" (one successor edge per start, plus the roots), that is at most
  about 2.9 × 10^6 edges in total, plus the SCC roots.

Checking that in the kernel means a reflective checker. It would need:
* W1/W2 and the count-level abstraction, with the LRU lifting of §3.3, proved in Lean;
* a `decide`-style evaluation of millions of successor computations, which is far beyond what
  `decide` handles in practice. The library does not use `native_decide`.

So a direct formalisation of the search **does not look feasible at reasonable cost**. The
promising route is a **human case analysis**, and the data suggest it may be short:
* every table dies on `C_5` or `C_6`;
* the centralised adversary alone suffices (Section 5);
* the `C_5` survivors form one explicit family that wins from a single start.

That analysis would split on the few views `0(1)0`, `0(1)1`, `0(1)2`, `0(2)1`, `1(2)1`, and give
centralised adversary strategies on `C_5`/`C_6`. It has not been attempted.

## 5. Stage 4: k = 4 with weaker adversaries (2.4 CPU-min)

Commands:
* `.venv/bin/python stage1.py central logs/stage4_k4_central.tsv` (65.6 CPU-s);
* `.venv/bin/python stage1.py pernode logs/stage4_k4_pernode.tsv` (75.5 CPU-s).

The fairness lifting of §3.3 still applies: LRU within one robot per step.

| adversary | killed on `C_5` (a / ab / b) | killed on `C_6` (ab / b) | survivors |
|---|---|---|---|
| full SSYNC | 10,336 / 31,452 / 97,370 | 0 / 810 | 0 |
| at most one robot per node per step | 10,336 / 60,804 / 67,856 | 108 / 864 | 0 |
| **centralised** (one robot per step) | 10,336 / 68,836 / 59,176 | 248 / 1,372 | **0** |

Under the restricted adversaries, more tables survive `C_5`: 1,620 (centralised) and 972 (per
node). These include all 810 SSYNC survivors. Every one of them still dies on `C_6`.

So **for `k = 4` a centralised scheduler is already enough**. That is evidence for a uniform,
Datta-style adversary (plan §6, second row). Whether the centralised adversary also kills every
`k = 5` table is not known: no `k = 5` restricted run was made.

## 6. Stage 2: the k = 5 lazy DPLL pilot (9.5 CPU-min, cap 10)

`dpll.c` is the lazy DPLL of plan §3.4 with plain chronological backtracking (no conflict
clauses). It evaluates partial tables:
* *adversary wins under P alone*: only assigned movers are activated, an unassigned occupied
  view is never a fairness hit, and "terminal" needs every occupied view assigned `N`;
* *win*: no configuration with an unassigned view is reachable.

It visits rings in cascade order. It stops at the first `CLOSED` ring (prune) or at the first
`OPEN` ring, where it branches on the unassigned view that occurs most often in its non-bad
configurations. Build: `cc -O2 -Wall -o dpll dpll.c -lm`.

| run | command | CPU | result |
|---|---|---|---|
| validation, `k = 4`, ring `C_5` only | `./dpll dfs 4 "5" 120` | 0.8 s | 74,288 nodes, 315 partial survivors = exactly Stage 1's 810 |
| validation, `k = 4`, full cascade | `./dpll dfs 4 "5,6,7,8,9,10,11,12,3,4" 120 stop` | 0.8 s | COMPLETE, closed fraction 1, 0 survivors, kills on `C_5` (39,504) and `C_6` (630) |
| C oracle vs Python oracle | `.venv/bin/python validate_c.py 3 40` | 18 s | 63,080 starts, 0 mismatches |
| **`k = 5` Knuth estimate** | `./dpll knuth 5 "6,7,8,9,10,11,12,13,3,4,5" 150 1` | 150 s | 229,913 random probes, mean depth 16.4 (22 views): **5.7 × 10^7 nodes, 3,168 CPU-s = 0.88 CPU-h** (s.e. 0.005 h) |
| **`k = 5` DFS pilot** | `./dpll dfs 5 "6,7,8,9,10,11,12,13,3,4,5" 420 stop` | 420 s | 1.05 × 10^7 nodes, 5.5 × 10^6 closed leaves (`C_6`: 5,399,252; `C_7`: 116,984), **0 survivors**, closed fraction **0.0582** → **2.0 CPU-h** extrapolated |

**Extrapolation for Stage 3.** It comes to 0.9–2.0 CPU-h on one core, so below the plan's
4 CPU-h cap.
* The DFS figure is biased by the order of exploration.
* The Knuth estimator is unbiased, but it can underestimate heavy-tailed trees. Its standard
  error reflects only the probes it saw.
* The machine was heavily loaded during the pilot (load average about 40 from other jobs). CPU
  time was measured as process CPU, but contention can slow each CPU-second. A safe planning
  figure is **≤ 3 CPU-h on one core**, or about 1.5 h each on two cores if the root is split.

`dpll.c` has no checkpointing yet. A split by the first branch view, for two cores, is a small
change.

**CPU totals:**

| stage | CPU |
|---|---|
| 0 | 0.6 min |
| 1 | 1.7 min |
| 2 (validation 0.3 + pilot 9.5) | 9.8 min |
| 4 (including mining) | 2.4 min |
| **total** | **≈ 14.2 CPU-min**, one core, no parallel runs |

## 7. What remains open, and what needs approval

* `k = 4` is settled computationally under SSYNC. The gap is still open for `k ≥ 5`, so the row
  stays STATED ONLY.
* **Stage 3** (full `k = 5` DPLL): extrapolated at 0.9–2.0 CPU-h. This needs approval: up to
  3 CPU-h on one core (or 2 cores with a root split). Stop rule 2 (a survivor up to `N = 13`
  halts the search and goes to Stage 5) stays in force.
* Cheap and not yet approved: run the **centralised** adversary for `k = 5` inside the DPLL,
  after adding the adversary modes to `dpll.c`. If it also kills everything, it supports a
  uniform-adversary proof. Its cost is about the same as Stage 3.
* A human case analysis for `k = 4` (centralised adversary, `C_5`/`C_6`) is the realistic route
  to a Lean lemma for `k = 4`. It needs no CPU.

## 8. Files

All in `search/ring-async-stop-one-colour/`:
* `oracle.py`
* `mcstart.c`
* `stage0.py`
* `stage1.py` (Stages 1 and 4)
* `validate_c.py`
* `dpll.c`
* `mine.py`
* `logs/`: `stage0.txt`, `stage1_k4_ssync.{tsv.gz,summary.txt}`,
  `stage4_k4_{central,pernode}.{tsv.gz,summary.txt}`, `stage4_mining.txt`,
  `stage2_validate_c.txt`, `stage2_k4_ring5.txt`, `stage2_k4_full.txt`,
  `stage2_k5_knuth.txt`, `stage2_k5_dfs_pilot.txt`

`proto.py` and `sample.py` are unchanged. The `.tsv` logs were gzipped after the runs; `mine.py` reads the unzipped files (`gunzip -k logs/*.tsv.gz` first).
