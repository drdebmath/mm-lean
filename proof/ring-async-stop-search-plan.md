# Search plan: one colour, terminating ring exploration under SSYNC/ASYNC (`OneColourGap`)

Status: **plan only** (6 November 2026). Nothing beyond a few CPU-seconds of sanity checks was
run (Section 5). Stages 0–2 below need about 20 CPU-minutes, above the standing 10-minute limit,
and Stage 3 needs a separate approval. See Section 8 for what has to be approved.

Context: `proof/ring-async-stop-one-colour.md` (commit 2831ae0) reduces the lower half of
`exploration-luminous.obligation_optimal_colours_ring_async_stop` to `OneColourGap`
(`MobilityMatters/Survey/ExplorationLuminous/GeneratedRingAsyncStop.lean`). `OneColourGap` says
that no algorithm with one colour, at least four robots and a designated start (towers allowed)
explores every ring `C_n`, `n ≥ 3`, and terminates under ASYNC. `oneColourGap_of_ssync` reduces it
to the SSYNC version `OneColourGapSSYNC`.

## 1. What exactly is searched (the model, read off the Lean files)

**Views** (`Papers/Ooshita2022Ring.lean`, `View`, `view`). The visibility is `φ = 1`. A robot on
node `x` sees the multisets of colours on `x − 1`, `x`, `x + 1`, and its own colour. With one
colour (`Fin 1`) a multiset is a number, so a view is a triple of counts `(l, o, r)` with
`o ≥ 1` and `l + o + r ≤ k`. Multiplicity detection is **exact** (strong): the robot sees the
number of robots on each node. Towers are allowed in the start and at every later time. On
`C_3` the two neighbours are distinct nodes, so `l + o + r = k` there.

**One colour means oblivious robots.** The light cannot change, so the only memory is the
configuration. A configuration is a count vector `c ∈ ℕ^n` with `Σ c = k`. Robots on one node
see the same view, so they are interchangeable except for fairness (Section 3.4).

**Rule table** (`Algo`, `WellDefined`, `act`). For each view the rule is `none` or a pair
(colour, move) with move ∈ {`stay`, `←`, `→`, `← ∨ →`}. `WellDefined` forces
`A(v.rev) = mirror(A v)`. So:
* an asymmetric view (`l ≠ r`) has one of `none`, `stay`, `either`, *toward the side with fewer
  robots* (`S`), *toward the side with more robots* (`B`). `act` tries the forward view first,
  and `WellDefined` makes the absolute target independent of the orientation, so **all robots
  of one node move in the same absolute direction** unless the rule is `either`;
* a symmetric view (`l = r`) has `none`, `stay` or `either`.

Two w.l.o.g. reductions, each of the form "restricting the algorithm keeps a solution a
solution". Both are short Lean lemmas, not yet written:
* **(W1) `stay` → `none`.** A `stay` action never changes the configuration, so the executions of
  the two tables have the same configurations and the same activations. `NoEnabled` only gets
  weaker. So if a table with `stay` solves `C_n`, the table with `none` in its place does too.
* **(W2) asymmetric `either` → `S`.** Each execution of the new table is an execution of the old
  one, with the scheduler's `dir` fixed, and the set of enabled robots is the same. So solutions
  carry over.

The search space for a team of `k` robots is therefore `{N, E}^{sym(k)} × {N, S, B}^{asym(k)}`,
indexed by canonical views `(min(l,r), o, max(l,r))`:

| k | views | symmetric | asymmetric orbits | tables `2^sym · 3^asym` |
|---|---|---|---|---|
| 4 | 13 | 6 | 7 | 139,968 |
| 5 | 22 | 9 | 13 | 8.2 × 10^8 |
| 6 | 34 | 12 | 22 | 1.3 × 10^14 |
| 7 | 50 | 16 | 34 | 1.1 × 10^21 |

(Computed by `search/ring-async-stop-one-colour/proto.py`.) There is no further symmetry on
tables: reflection is already built into `WellDefined`, and there is only one colour to permute.

**Starts.** The start is the algorithm's, chosen per `n` (`RingAlgo.start : ∀ n, Config …`), and
may contain towers. The quantifier structure of the gap for a fixed team size `k` is

    ∀ T  ∃ n ≥ 3  ∀ start c on C_n  ∃ fair SSYNC execution from c that fails,

where "fails" means that some node is never visited, or the execution never reaches a
configuration with no enabled robot. A configuration with no enabled robot is frozen, so
`ExploresTerminating` holds exactly when such a configuration is reached after every node has
been visited. The search therefore treats **every** count vector on `C_n` as a candidate start
(all `C(n+k−1, k)` of them, towers included) and computes all winning starts at once.

**Adversary: SSYNC** (`Execution`). At each step the scheduler chooses a non-empty set of robots
(`active`). Each active robot executes a full cycle on the current configuration. For an
`either` robot the scheduler chooses the direction (`dir`), separately for each robot. Fairness:
every robot is active infinitely often. Activating a disabled robot is a no-op and is always
allowed. At the count level, one step chooses, for every enabled node `x` with `m` robots, a
number `j ≤ m` of robots to activate, and, for `E`, how many of the `j` go left. Steps that
activate only disabled robots can be dropped without loss (Section 3.4).

**Why SSYNC suffices for the refutation.** Every SSYNC execution is an ASYNC one
(`Execution.toAsync`, `exploresTerminatingA_toAsync`). So an SSYNC failing execution refutes
ASYNC solvability, and `oneColourGap_of_ssync` turns `OneColourGapSSYNC` into the gap. An SSYNC
search can therefore prove the gap (for the team sizes it covers), but it cannot refute it. If a
table survives SSYNC on every ring, the ASYNC adversary may still kill it. That case needs the
ASYNC search of Section 3.6.

## 2. Literature (local papers; no new web search in this round)

| paper | model | result | answers the gap? |
|---|---|---|---|
| Datta, Lamani, Larmore, Petit 2013 (`Datta2013Local.arxiv.pdf`), Thm 3.1, Lemmas 3.1–3.8 | `φ = 1`, oblivious, strong multiplicity, SSYNC (hence ASYNC); Def. 2.1: the protocol must work from **every towerless** start | no SSYNC exploration with stop for any `k < n` | **No.** The start is arbitrary and towerless; here it is designated and may have towers. The proof rests on Thm 2.1, which has a gap (`proof/datta2013-local-notes.md`, kept from the removed `Papers/Datta2013Local.lean`). Its adversary moves are the patterns to look for in Stage 4: peel one robot off a tower, activate both borders together, split a tower evenly. |
| Flocchini, Ilcinkas, Pelc, Santoro 2013 (`Flocchini2013Ring.pdf`) | global vision, weak multiplicity, ASYNC, towerless starts | `k ∤ n` needed, `Θ(log n)` robots | **No.** Different visibility. It explains (p. 4) why arbitrary starts with towers make terminating exploration impossible; that argument needs the start to be adversarial, not designated. |
| Lamani, Potop-Butucaru, Tixeuil 2010 (`Lamani2010Ring.pdf`) | global vision, ASYNC, towerless | 5 robots suffice | **No** (global vision). |
| Devismes, Petit, Tixeuil 2013 (`Devismes2013Probabilistic.report.pdf`) | probabilistic, towerless starts (Def. p. 7) | 4 robots | **No.** |
| Ooshita, Tixeuil 2022 (`Ooshita2022Ring.pdf`) | luminous, `φ = 1`, FSYNC/SSYNC/ASYNC, starts chosen among "solvable" ones | lower bounds for at most 3 robots with any number of colours; Table 1 quotes Datta for one colour | **No.** The library already uses its bounds for `k ≤ 3`. |
| Nagahama, Ooshita, Inoue 2023 (`Nagahama2023Ring.pdf`) | `φ ≥ 2` | — | **No** (other visibility). |
| `RingStopFourOblivious.walker4Ring_solves` (ours) | the generated FSYNC model | four one-colour robots from a start with a tower solve every ring under FSYNC | Shows that designated tower starts change the answer under FSYNC, so Datta does not transfer by citation. |

**Verdict:** I know of no published result on one-colour (oblivious) robots with `φ = 1`, designated
starts with towers, and terminating ring exploration under SSYNC or ASYNC. Confidence moderate:
this rests on the local papers and on the earlier search in `proof/human-proof.md` §7. The gap is
open.

## 3. Method

### 3.1 For a fixed team size the question is finite, and the ring search is self-certifying

For a fixed `k` there are finitely many tables. If **every** table fails on **some** ring `C_n`
with `n ≤ N` (failing means that no start on `C_n` wins), then the gap holds for that `k`, and
no theory about large `n` is needed. Conversely, if the gap holds for `k`, such an `N(k)` exists:
take the maximum over the finitely many tables of the ring that kills each one. So the
**increasing-`N` ring search is a semi-decision procedure for `gap(k)`**: it terminates exactly
when `gap(k)` is true. Survivors at a given `N` are candidates for refuting it.

### 3.2 The per-(table, ring) oracle: exact, at the count level

Input: a table `T`, a ring `C_n`, the team size `k`. Build the graph whose vertices are all count
vectors and whose edges are the non-null SSYNC steps. Label each edge with the set of nodes from
which at least one robot is activated. A start `c` **fails** iff one of the following holds:

* **(a) livelock.** From `c` one can reach a strongly connected component `S` that is
  non-trivial (it has an internal edge) and *fair*: for every node `x`, some configuration of `S`
  leaves `x` empty or has the robots on `x` disabled, or some internal edge of `S` activates `x`.
  This is a generalised Büchi condition with one set per node, so it is enough to check whole
  SCCs.
* **(b) early stop.** For some node `x`, a configuration with no enabled robot is reachable from
  `c` through configurations that all leave `x` empty, `c` included.

For (b), compute the backward closure from the terminal configurations with `x` empty, inside the
configurations with `x` empty, for each `x`. Rotation symmetry would allow `x = 0` only; the
prototype does all `x`. `T` survives `C_n` iff some start fails neither (a) nor (b).

### 3.3 Why the count level is exact (the fairness lifting)

The Lean model has labelled robots. If a labelled execution is fair, the edges it uses infinitely
often form a strongly connected subgraph `H`. If node `x` were occupied and enabled throughout
`H` and never activated, the robots there would never be activated. So `H` satisfies the
condition in (a).

Conversely, take a fair SCC and a closed walk `W` through all its edges, and repeat `W` forever.
Activate every disabled robot at every step. At a node where the walk activates `j` robots, pick
the `j` **least recently activated** robots there (LRU). Suppose robot `r` is activated only
finitely often. Then from some time on it sits on a fixed node `y`, so `y` is occupied in every
configuration of `W`.
* If `y` is disabled somewhere in `W`, `r` is activated there.
* Otherwise some edge of `W` activates `y`. Each time it does, LRU picks a robot older than `r`.
  The set of robots older than `r` is finite and can only shrink, so this cannot go on forever.

Either way we reach a contradiction. Directions for `either` are assigned to the picked robots in
any way that matches the counts.

Dropping null steps (only disabled robots activated) changes nothing. An infinite path made
mostly of null steps either has infinitely many non-null steps, which are kept, or stays at one
configuration forever, which is fair only if that configuration is terminal.

### 3.4 Branching on the table: a lazy DPLL search (for `k ≥ 5`)

For `k = 4` the 139,968 tables can simply be enumerated. For `k ≥ 5` the search keeps a
**partial** table `P` and works through the rings in the cascade order `n = k+1, k+2, …, N`,
then `3, …, k`. For each start it decides one of three things:
* **adversary wins under `P` alone.** Only robots whose views are assigned may be activated.
  Robots whose views are unassigned count as "enabled, never activated" in the fairness test.
  "Terminal" requires every occupied view to be assigned `N`. This is sound for every completion
  of `P`, because a completion can only add hits and edges.
* **robots win.** Every reachable view is assigned and neither (a) nor (b) holds.
* **undetermined.**

If every start on some ring is an adversary win, the branch is closed. The conflict clause is
the union of the views used by the certificates, which allows backjumping. Otherwise the search
branches on the unassigned view that occurs most often in the frontier of the undetermined
starts. A branch in which every ring passes is a **survivor**. Template:
`search/crash-f3/search.c` (lazy rule-table search with conflict-directed backjumping, in C).

SAT through `python-sat` is not recommended for the inner check. Encoding "no fair SCC is
reachable" needs ranking functions per node, and the explicit-state oracle is already exact and
fast. `python-sat` is useful only as a CEGAR master over the table variables, with blocking
clauses from the certificates. That is an option if the DPLL's own learning turns out weak.

### 3.5 Line confinement: why survivors should die on large rings, and how to test them

Call the property **LC(k)**: for every table and every start on `ℤ`, the SSYNC adversary keeps
every robot within a bounded distance `R` of its start, fairly, or drives the robots into a
terminal configuration. LC(k) implies gap(k). Cut `C_n` at an empty stretch of at least `2R + 3`
nodes, which exists by pigeonhole once `n > k(2R + 3)`. Lift to the line, where views are local.
Then the robots cover at most `k(2R + 1)` nodes.

Starts with large gaps are handled by induction on the size of the sub-team. Let `r_m` be the
excursion bound for `m`-robot clusters, and fix the threshold `D_m = 2·max_{j<m} r_j + 2`.
Clusters separated by gaps of at least `D_m` never interact. The `m`-robot game then only needs
shapes with all gaps `< D_m`: a finite graph of shapes up to translation, with edges weighted
`−1/0/+1` by the shift of the leftmost robot. The adversary wins from a shape iff it can reach
one of:
* a terminal shape;
* a split shape (a gap of at least `D_m`);
* a fair SCC that contains a cycle of weight 0. Such a cycle exists iff the SCC has cycles of
  both signs, or all its cycles have weight 0. When all cycles are ≥ 0, recurse on the tight
  edges.

This is a one-player graph problem for a fixed table. The table is the robots' only choice.

LC is **not** needed for soundness (3.1 is self-certifying). It is the diagnostic for survivors:
* a survivor with no line crawler must die on some larger ring, and the bound above tells which;
* a survivor **with** a crawler (unbounded drift under every SSYNC schedule) is a real candidate
  for refuting the gap.

The earlier experiment ("no crawler for 3 robots, span ≤ 8; none for 4 robots within 3
consecutive nodes") was this test, done partially.

### 3.6 ASYNC (only for SSYNC survivors)

`AsyncExecution`: Look, end of Compute and Move are separate events, the plan is computed at the
Look, and moves may use a stale view. With one colour, stages 1 and 2 behave the same (the colour
change is invisible). A pending "stay" (a disabled robot that has looked) can be merged with
"idle". The merged and the exact executions have the same configuration sequences in both
directions, because the adversary can run a disabled robot's whole cycle in one instant
(`phases = 3`). Per robot, the state is then **idle, pending ←, or pending →**, with absolute
directions. The count-level state is a vector of `3n` slot counts, so there are
`C(3n + k − 1, k)` states:

| k, n | states |
|---|---|
| k = 4, n = 8 | 17,550 |
| k = 5, n = 10 | 278,256 |

Fairness: every robot Looks infinitely often. This is the same generalised Büchi test as in
3.2, with one set per slot (node, status), using the same LRU lifting. Terminal means every
occupied view is `N` and no robot is pending `←` or `→` (`ExploresTerminatingA`, `Quiet`).

Reuse: `search/ring-odd-async/mc.c` is already a labelled SSYNC/ASYNC terminating-exploration
model checker for **4** oblivious robots, in this merged ASYNC semantics ("stay = null cycle").
It is the independent cross-check for `k = 4` and the base for `k = 5`.

### 3.7 How a found algorithm would be verified for all `n`

1. Run the oracle on `n ≤ 40` (SSYNC), and under ASYNC on `n ≤ 12`.
2. Run the line analysis (3.5): identify the crawler shape and its period, the landmark shape
   and the closing pattern.
3. Write a hand proof for all `n`. It must hold for every SSYNC (or ASYNC) execution, not a
   single trajectory as in `walker4Ring_solves`. The pattern to follow is
   `algorithm4SeqRing_solves_async`: phase invariants plus `PhaseData`. Formalise it in Lean.
   The result would be a `not_…` theorem: the row is false in this model.

## 4. Stages, sizes, CPU estimates, stop rules

Configuration counts `C(n + k − 1, k)` per ring:

| k | n = k+1 | k+2 | k+3 | n = 12 |
|---|---|---|---|---|
| 4 | 70 | 126 | 210 | 1,365 |
| 5 | 252 | 462 | 792 | 4,368 |
| 6 | 924 | 1,716 | 3,003 | 12,376 |

Memory is negligible for SSYNC: at most about 10^4 configurations × 10^2 edges per (table, ring).

| stage | what | size | CPU estimate | approval |
|---|---|---|---|---|
| **0. validation** | Cross-check the count-level oracle (`proto.py`) against the labelled checker `mc.c` (SSYNC and ASYNC, `k = 4`) on about 200 random tables, `n = 5..8`. Unit-test W1/W2 on random tables (a table and its reduction have the same winning starts). | 200 tables × 4 rings | < 1 CPU-min | within limit |
| **1. k = 4 exhaustive** | Enumerate all 139,968 tables. Cascade `n = 5, 6, …, 12`, then `3, 4`. Record, for each table, the ring that kills it and the kind of certificate (livelock or early stop). | 1.4 × 10^5 tables | measured 0.86 ms per table (Python, cascade with early exit) → **≈ 2–3 CPU-min** | within limit by itself |
| **2. k = 5 DPLL pilot** | Write the lazy DPLL of 3.4 in C (from `crash-f3/search.c`), with the oracle in C. Validate on `k = 4`: it must give the same survivors as Stage 1. Then run `k = 5` for 10 CPU-min, logging the number of nodes and the **closed fraction** of the table space (Σ over closed branches of `∏ 1/branching`). | — | 10 CPU-min hard cap (plus about 1 min for the `k = 4` validation) | **needs approval** (together with 0–1 the total is ≈ 15–20 min) |
| **3. k = 5 full** | Finish the `k = 5` DPLL. | extrapolated from Stage 2 | brute force in C would be 8.2 × 10^8 × ~50–100 µs ≈ **12–23 CPU-h**. The DPLL should be 10²–10⁴ times smaller, since random tables die at the first ring 99% of the time. The real figure comes from the pilot's closed fraction. | **separate approval**, with a cap (proposal: at most 4 CPU-h on at most 2 cores, only if the pilot extrapolates below the cap) |
| **4. mining** (cheap, after 1 and 3) | Re-run Stage 1 with restricted adversaries: (i) centralised (one robot per step), (ii) at most one robot per node, (iii) full SSYNC. If one restricted class kills every table for `k = 4, 5`, that suggests a uniform adversary, which is a candidate for a proof for all `k`. Cluster the certificates by Datta-style pattern. | 3 × Stage 1 | ≈ 6–8 CPU-min | approval (small) |
| **5. survivors** (only if any) | Apply 3.5 and 3.6 to each survivor: SSYNC on `n ≤ 40`, line crawler test, ASYNC on `n ≤ 10` with `mc.c` or its `k = 5` extension. | per survivor: seconds (SSYNC), about 1 CPU-min (ASYNC, `k = 5`, `n = 10`) | ≤ 10 CPU-min | within limit per batch |
| **6. k = 6** | Only if Stage 3 shows the DPLL tree growing slowly from `k = 4` to `k = 5`. 1.3 × 10^14 tables; brute force is impossible. | extrapolated | unknown; ask again | separate approval |

Measured baselines (Python prototype, single core): one (table, ring) check takes 1 ms
(`k = 4, n = 6`), 13 ms (`k = 4, n = 10`) and 38 ms (`k = 5, n = 9`). With early exit, a table
costs 0.86 ms on average for `k = 4` and 5.0 ms for `k = 5`. A random sample survives as follows:

| k | tables sampled | survive `n = k+1` | survive `n = k+2` |
|---|---|---|---|
| 4 | 3,000 | 19 | 0 |
| 5 | 600 | 5 | 0 |

**Stop rules.**
1. Stop a stage when it finishes, or when its cap is reached. Never continue past a cap without
   asking.
2. If any table survives every ring up to `N = k + 8`, stop the enumeration and go to Stage 5.
   A real candidate outranks completeness.
3. If the Stage 2 extrapolation for `k = 5` exceeds 4 CPU-h, do not ask for Stage 3 as planned.
   Report the extrapolation instead, and propose a better encoding first, for example a
   learned-clause CEGAR with `python-sat`.
4. Never touch other processes. Run on one core unless Stage 3 approval says two.

**Total.** Stages 0–2 and 4 come to about 20–25 CPU-minutes. Stage 3 is at most 4 CPU-h,
conditional on the pilot. Stage 6 is not planned.

## 5. Sanity checks already run (a few CPU-seconds in total)

The files are `search/ring-async-stop-one-colour/proto.py` (the exact count-level SSYNC/FSYNC
oracle of 3.2) and `sample.py`.
* **The oracle reproduces `walker4Ring_solves`.** With the walker's table
  (`RingStopFourOblivious.rule4`), the start `[1, 1, 2, 0, …]` wins under FSYNC on every
  `n = 3..9`.
* **Under SSYNC the same table has no winning start for `n ≥ 5`.** This is consistent with the
  table being FSYNC-only.
* A first version propagated "early stop" backwards past the node that had been visited. The
  walker check caught it, and it is fixed (the closure for (b) stays inside the configurations
  with `x` empty).
* The timings and survival rates above. They come from random tables, which are not adversarial
  candidates, so they say nothing about whether a crawler-based table exists.

## 6. What each outcome means for the row

| outcome | meaning | for the row `optimal_colours_ring_async_stop` |
|---|---|---|
| Every table dies, for `k = 4` (and 5, 6, …) | `OneColourGapSSYNC` holds for those team sizes: a computer result | **Not closed.** `OneColourGap` quantifies over **all** teams `k ≥ 4`, and no finite search covers that. A Lean lemma for `k = 4` would need either (i) a verified checker (W1/W2, the count-level abstraction with the LRU lifting of 3.3, and kernel evaluation of 1.4 × 10^5 table checks, which is probably too slow for `decide`; `native_decide` would add an axiom the library does not use), or (ii) a human case analysis distilled from the certificates, if they fall into a few patterns, formalised by hand. Either way the gap would become "`k ≥ 5`" (or "`k ≥ K+1`") and the row stays **STATED ONLY**. |
| Stage 4 finds a uniform adversary class (e.g. centralised) that kills every table for `k ≤ 5` | evidence for a general lemma | Candidate route to the full gap. The extra argument needed is a proof of LC(k) for every `k` (no SSYNC crawler for one-colour, `φ = 1` robots), or a direct Datta-style induction over tower sizes for designated starts. Neither is in hand. There is no monotonicity in `k` to exploit: under FSYNC, 3 robots fail and 4 succeed. |
| A table survives SSYNC on every tested ring, has a line crawler, and survives ASYNC on small rings | candidate refutation | If 3.7 succeeds (hand proof plus Lean for all `n`), `OneColourGap` is **false**, the colour complexity in this model is 1, and the row is **false in this model**, recorded like `lb_Datta2013Local_ring_fsync_stop_1`. By the coordinator's rule, check whether the falsity comes from the model (designated starts with towers) or is faithful to [Ooshita2022Ring] §2.1 (whose starts may contain towers). |
| An SSYNC survivor that ASYNC kills | `OneColourGapSSYNC` is false for that `k`; `OneColourGap` is still open | The SSYNC route (`oneColourGap_of_ssync`) is closed. The search must be redone under ASYNC (3.6), with about 50–100 times more states. Ask before running it. |
| Budget runs out (Stage 3 refused or too large) | `k = 4` settled computationally, `k ≥ 5` evidence only | The row stays STATED ONLY; the report records the counts. |

## 7. Caveats

* The oracle and the exactness argument (3.3) are mine. Stage 0 cross-checks them against an
  independent labelled checker before any result is trusted.
* W1/W2 and the count-level lifting are argued here, not formalised.
* Starts are quantified over all count vectors on each ring. That is the model's notion
  (`Config (ZMod n) (Fin 1) k`, towers allowed).
* The search covers team sizes `k ≤ 5` (at most 6). The gap is about every `k ≥ 4`.

## 8. What needs approval

1. **Stages 0, 1, 2 and 4** together: about 20–25 CPU-minutes on one core. This is above the
   10-minute standing limit. Stage 2 is capped at 10 minutes.
2. **Stage 3** (`k = 5` full DPLL), only if the pilot extrapolates to at most 4 CPU-h: up to
   4 CPU-h on at most 2 cores. Asked again with the measured extrapolation before it starts.
3. Stage 6 is not requested.
