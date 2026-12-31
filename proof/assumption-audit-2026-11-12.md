# Assumption audit of the generated models (12 November 2026)

Read-only audit. No Lean file, script, tracker or generated file was changed; nothing was built
beyond reading. Scripts and their outputs are in `search/assumption-audit/`:

| file | what it does |
|---|---|
| `axes_table.py` | parses every `def axes_<v> : <T>Axes where` of `MobilityMatters/Survey/*/Models.lean` (355 definitions, all matched to a survey variant), the builder of each `model_<v>`, the survey's recorded assumptions (pinned data `ownscratch/pinned/data`), which fields are recorded and which are defaulted, and the class of every tracker row (`site/build_progress.family_rows`), joined to its variant through the `assumptions_<v>` hypothesis of the obligation in `Formalization/Claims.lean`. Writes `axes.json`, `values.txt`. |
| `defaults.py`, `step2.py` | step 2: every defaulted field, its value, its survey level, and whether the family's survey entry lists the axis in `ignore_axes` (`defaults.txt`, `step2.md`). |
| `rows.py` | PROVED / restricted rows per variant, by kind (`ub` result, `lb` lower bound, `opt`, `open`). |
| `cross.py` + `flags.json` | step 3: joins the engine findings (`flags.json`: type, field, value, builder, class) with the rows. |

Counts. 355 axes definitions: GraphAgentAxes 92, PlaneAxes 63, SearchAxes 57, GraphRobotAxes 38,
MatterAxes 31, MTAxes 28, CFAxes 10, BlackHoleAxes 9, BroadcastAxes 7, GatherAxes 7, DecideAxes 5,
EDAxes 5, UDAxes 3. Tracker rows at the time of the last run: **462 proved**, 68 restricted
(PROVED with a qualifier, WEAKENED, …), 260 vacuous, 604 stated, 7 refuted, 1 pending. (465 at the
start of the audit; the three `exploration-luminous/ring_oblivious_async_stop` rows moved to
STATED ONLY with the uncommitted item-32 change in the working tree.)

Directions used throughout. An **upper bound** (a result, `ub`, the upper half of `opt`) proved
against a *weaker adversary* or for *more capable robots* than recorded is **affected**; proved
against a stronger adversary or for less capable robots it is safe. A **lower bound /
impossibility** (`lb`, the lower half of `opt`) proved for *less capable robots* or against a
*stronger adversary* than recorded is **affected**; the converse is safe.

---

## 5. Needs immediate attention (ranked; read this first)

Classes: **(i)** booked plain PROVED, but the theorem does not establish the survey's claim in the
recorded model (the gap is on a recorded assumption, in the unsafe direction, and the booking
does not say so); **(ii)** the theorem is correct and the gap is real, but either the booking
already carries a qualifier, the gap is on an axis the survey does not record, or the
mathematical argument evidently carries over to the recorded model, so the claim is very likely
true while the certificate is weaker; **(iii)** cosmetic or preventive: no PROVED row is
affected today, but the next proof on that variant can be wrong or impossible.

### (i) Rows that may be wrongly counted as PROVED — 7 rows

1. **`dispersion/directed`: an upper bound for directed graphs proved on bidirected graphs only.**
   1 PROVED (`obligation_Italiano2022Directed_directed_0`) + 1 restricted (`…_directed_1`).
   The graph-agent engine has no directed graphs: `direction = directed` is read as undirected
   (every port graph has reverse ports; `Assemble/GraphAgents.lean:183`, "the value `undirected`
   is assembled"). The tracker row itself says "the engine's graphs are bidirected; `axes_directed`
   differs from `axes_base` only in `direction`, which the solver does not use", and books plain
   PROVED. The survey's bound is in `Δ_out` on directed graphs; the theorem is about undirected
   ones. *Direction:* weaker adversary for an upper bound → affected. *Smallest fix:* re-book as
   PROVED (WEAKENED: BIDIRECTED GRAPHS) now; then either a directed port-graph engine, or the
   generator refuses the value (no model), as it already does for unassembled values of the
   black-hole and moving-target families. The two lower bounds (`lb_…directed_0`,
   `lb_…directed_hop_0`) are safe in direction (a cycle usable both ways is a directed instance).

2. **`uniform-deployment-graphs/static_ring`: upper bounds for ASYNC proved on the atomic engine.**
   4 PROVED rows: `obligation_Shibata2018Uniform_static_ring_0`, `…_0_moves`,
   `obligation_optimal_moves_static_ring` and `obligation_optimal_time_static_ring` (their upper
   halves). The variant records `timing = async`. `model_static_ring` is
   `Assemble/UniformDeployment.lean`: look–compute–move is one atomic step, activations may be
   simultaneous, there is no transit, and tokens sit on the homes from round 0 (tracker caveats 3
   and 4, `verify/survey/uniform-deployment-graphs.md:66-76`). The source's FIFO event engine
   exists (`model_static_ring_fifo`, `Assemble/UniformDeploymentAsync.lean`) and rows 3–4 are
   already booked over it. *Direction:* weaker adversary for an upper bound → affected.
   *Fix:* re-prove rows 1–2 over `model_static_ring_fifo` (the `O(k log n)` solver is simpler than
   the `O(log n)` one already done there), or re-book them PROVED (ATOMIC ASYNC).

3. **`collaborative-exploration/tree_silent`: a lower bound for labelled trees proved for agents
   that cannot read node labels.** 2 PROVED (`obligation_lb_Fraigniaud2006Collective_tree_silent_0`,
   `obligation_optimal_time_tree_silent`). The variant records `node-ids = labelled`; the view of
   `assembleT` never reads the node labels (all 12 `nodeIds := .labelled` variants). The proof
   builds the hard tree after the solo runs of the robots; with labels, the solo runs depend on the
   labels too. The adversary also picks the labels, so the argument very likely survives (label the
   nodes canonically as the tree is built), but the theorem does not say so. *Direction:* lower
   bound with less capable robots → affected. *Fix:* put the node label in the view when
   `nodeIds = labelled` (it is a field of the instance already) and re-check the proof, or re-book
   PROVED (ANONYMOUS NODES).

### (ii) Correct, but weaker than the survey's claim

4. **Distance lower bounds proved in a model that withholds a recorded capability.**
   4 PROVED (+2 restricted): `dispersion` `lb_Kshemkalyani2022GlobalJ_global_0`
   (`communication = global`, read as local by `assembleTCounted`), `lb_Italiano2022Directed_directed_hop_0`
   (`h-hop`, read as local), `lb_Kshemkalyani2020Grids_grid_oriented_0` and
   `lb_Kshemkalyani2020Grids_crash_grid_oriented_0` (`orientation = oriented`, never read).
   Restricted: `…grid_oriented_1`, `…byzantine_grid_0`. Each bound is a distance bound (`Ω(k)`,
   `Ω(√k)`: agents cross one edge per round), which no communication or compass can beat, and
   the tracker keeps the communication-independent versions (`Proofs.…global_0_trajectory`,
   `GridOrientedExport.orientedtime`). *Fix:* re-book with the trajectory theorems as the evidence,
   or make the generator route `global` to the capability engine (`assembleCap` already implements
   global for `dynamic_global`) and refuse `h-hop` and `oriented` until they exist.

5. **Fault budget fixed to 1 where the survey's statement is for every `f`.** 22 PROVED rows (ub 7,
   lb 13, opt 2) in 9
   variants: `dispersion/crash` (lb 2, ub 1); `evacuation` `line_crash` (1, 1),
   `disk_byzantine_wireless` (lb 2), `disk_byzantine_f2f` (lb 2, ub 1), `disk_crash_f2f` (lb 2,
   ub 1), `disk_search_crash` (lb 1, opt 1, ub 1); `gathering-graphs/weak_byzantine` (lb 1);
   `linear-search` `line_crash` (lb 1, opt 1, ub 1), `line_byzantine` (lb 1, ub 1). Plus 4
   restricted Byzantine-dispersion rows. The generator tables `GRAPH_CRASHES`,
   `SEARCH_FAULT_BUDGET` and `PLANE_FAULT_BUDGETS` say "the smallest meaningful budget, 1". An
   `f`-free impossibility at `f = 1` lifts to every `f ≥ 1` (budget-1 runs are budget-`f` runs).
   The 7 upper bounds, and the bounds whose formula contains `f` (e.g. `1 + 2π(f+1)/k`), are
   proved at `f = 1` only. *Fix:* parameterized models (`axes_byzantine_fsync_with_budget f`
   already exists for plane gathering) and per-`f` obligations; until then the trackers should
   say "at f = 1".

6. **Evacuation, face-to-face with Byzantine robots: two lower bounds rely on crippled
   communication.** 2 PROVED (`lb_Georgiou2023OptimalCircle_disk_byzantine_f2f_0`,
   `lb_Czyzowicz2014Evacuating_disk_byzantine_f2f_1`, tracker rows 102–103). `NewsReaches
   .byzantine` asks for the f2f channel in the run of `w` only (`Assemble/Search.lean:1103`), so in
   effect a robot can react only to its own discovery. Row 103's proof says "the news is a
   discovery (`news_found`)". Both arguments (the light cone; each exit reached by two robots) also
   hold when news travels by meetings at speed 1, so the claims are very likely true.
   *Direction:* lower bound with less communication → affected in principle. The upper bound
   `Leonardos2023Symmetric_disk_byzantine_f2f_0` (PROVED) is also over a weaker adversary:
   Byzantine robots move as the algorithm says and only lie. I checked it: before the meeting at
   the centre the motion is fixed, and after it the motion depends only on the transcript, so a
   deviating Byzantine robot can only be absent (a silent lie) — low risk. *Fix:* in the engine,
   ask for the channel in both runs of the pair for `.byzantine` (the `crash`/`none` repair of
   `proof/search-commok-repair.md` §4.4 left it out), and relay news through meetings
   (`NewsReaches` takes a direct `Learns` only).

7. **`uniform-deployment-graphs`: impossibility for releasable tokens proved for tokens fixed at
   the homes.** 3 PROVED (`dynamic_ring_exact`: `obligation_optimal_memory_…`, `…_moves_…`, `…_time_dynamic_ring_exact`,
   all from `Impossibility.exact_impossible`). Tracker caveat 3:
   "this restricts the algorithm class for the impossibility, which the paper proves for
   releasable tokens". The `Ω(kn)` moves lower bounds (`static_ring` 5 and 7,
   `dynamic_ring_almost` 16 and 18) are distance arguments and carry over. *Fix:* let the program
   choose when and where to drop its token, then re-check `exact_impossible`.

### (iii) Preventive: no PROVED row affected today

8. **Graph-agent ASYNC time is degenerate (26 variants).** `Timing.predicate .async = σ.Fair`
   (`GraphAgents.lean:1883`) allows empty rounds, and `TimeBound` counts rounds after `execDelay`
   (`:2513`). So `timeBounded` fails on every non-trivial instance: every `NeedsOmegaTime*` row
   holds through the disjunct `¬ timeBounded` (`TeamFromInstance.lean:550-553`), and every
   O-time row is unprovable. The PROVED async time lower bounds do not use this escape: they go
   through the synchronous distance argument (`any_uniformTimeLower`), and the exploration `stop`
   rows are real impossibilities. *Fix:* count async time in epochs (rounds in which every live
   agent has completed a cycle), as the survey's async measures do. Also guard the trackers
   against booking an `Ω`-time row whose proof takes the `¬ timeBounded` branch.

9. **Unique identifiers are `{0,…,k−1}` and free in memory outside dispersion.**
   `LabelsOk` (`GraphAgents.lean:1725`). In `leader-election-agents` (both variants, `assembleT`),
   "leader := my label is 0" elects at round 0 with no move and no memory, so every row there could
   be "proved" trivially (all are STATED ONLY now). The same small label space shapes
   gathering-graphs, mis, mst, bfs, subgraph-counting and collaborative-exploration. Only
   rendezvous was moved to arbitrary labels (`GraphAgentsArbitraryLabels`), and only dispersion
   counts the label (`assembleTCounted`). *Fix:* use the arbitrary-label instance and the label
   charge in every `ids = unique` family (one generator table, like `COUNTED_IDS_EXCLUDED`).

10. **"Dynamic" graphs still never change in 6 variants.** `dynamic-exploration`
    `v_1_interval`, `temporal` (`assembleT`); `exploration` `dynamic_ring`, `temporal_offline`,
    `dynamic_labelled`; `treasure-hunt/dynamic` (`assemble`). `graphAgentSystem` walks the fixed
    `w.G`, and `dynamicExplorationRead` reads the goal on `fun _ => w.H`. The 11 Nov fix covered
    dispersion (`assembleCap`) and the dynamic ring (`DynamicRing`) only. 0 PROVED rows. *Fix:*
    route these variants through `dynAgentSystem`/`RoundGraphsOk` (`GraphAgentsDynamic.lean`), or
    refuse the value.

11. **Values the graph-agent engine carries but never reads.** `nodeIds = labelled` (12
    variants), `orientation = oriented` (3), markers (pebbles), advice, help,
    `knowledge = map / nDelta / known`, `nodeMemory = whiteboard` (adversary-written and read-only
    for the agents), and `algorithm = randomized` (read as deterministic). The same "randomized
    read as deterministic" holds in the plane (9 variants), graph robots (1) and matter (8).
    Decontamination's monotonicity is dead code: it is asked only when `knowledge = .unknown`,
    which no variant carries (`unknown_monotone` has `.none`). Beyond items 1, 3 and 4, 0 PROVED
    rows are affected, but each is a lower bound waiting to be proved for weaker agents, or an upper
    bound that cannot be. *Fix (one rule):* the generator emits no model for a value whose engine
    branch is missing — the rule `BLACKHOLE_AXES`/`MOVINGTARGET_AXES` already follow — instead of
    a model that silently reads it as level 0.

12. **Plane, limited visibility.** The radius `V = 1` is a global length, while all 8
    `visibility = limited 1` variants keep the default unit `variable`, so the robots never know
    `V`. The sources checked by the plane reader (Degener 2011, Castenow 2022, Ando 1999) give `V`,
    and their algorithms use it. `uniform-circle-formation/fat-async-limited` is degenerate: fat
    centres start at distance at least 2 (`FatConfig`), but sight is centre to centre with radius
    1 (`SeesLimited`), so no robot sees any other at the start. 0 PROVED rows. *Fix:* route
    `unit = known` (or a known-`V` flag) per source in `PLANE_UNIT_ROUTING`; give the fat
    limited variant a radius larger than 2.

13. **Search/evacuation engine.**
    - **Chauffeuring (3 variants) is unfaithful on five counts:** the domain is any convex set,
      not the unit disk; speeds are arbitrary; the deadline is absolute, not a ratio; the crashed
      robot's position is part of the instance shape, so it is known; and a Byzantine fault with
      budget 1 is invented by the level-0 default although the survey records none.
    - **Two exits** (`two_exits_*`): only the designated exit counts as news. The two proved
      lower bounds stay sound because they keep both exits unseen.
    - **F2F news is never relayed** through a third robot.

    0 PROVED rows are affected. *Fix:* chauffeuring needs its own goal (ratio) and fault
    defaults (`faults := .none` in `SEARCH_FAMILY_DEFAULTS`); `Found` should accept any exit.

14. **Programmable matter.**
    - **The amoebot axes are mostly weaker than recorded:**
      - orientation is re-chosen by the adversary every round (`MatterEnv`), so `direction` and
        `full` behave as `none` under sequential and strong schedulers;
      - oblivious leader election is impossible by the model's shape for `n ≥ 2`;
      - `memory = constant` has no neighbour communication;
      - `scheduler = weak` is fair SSYNC;
      - `randomized` is ignored;
      - `mayDisconnect` takes its reconnection time from the program.
    - **The one PROVED row is safe:** `stationary_chirality` lb is a symmetric-pair argument that
      holds with persistent frames and with communication.

    4 rows are restricted (TEAM 2).

15. **Graph robots, oblivious exploration: the record says less than the engine gives.** The
    oblivious-ring model gives `multiplicity = strong`, but the survey text says robots see "no
    robot, one robot or a tower" (weak). The docstring at `GraphRobots.lean:2034` claims "the
    variants carry `multiplicity := .weak` (the generator's table `GRAPHROBOT_OVERRIDES`)"; no such
    entry exists. The model also ignores `visibility` (the whole ring is seen, as in the papers),
    runs ASYNC as fair atomic rounds (`Scheduler.holdsRun .async`, line 326), and reads `exclusive`
    as a filter on runs (`obliviousRingEnv`, line 2185). All 12 PROVED rows of the family are lower
    bounds, so each of these makes them stronger. The 2 upper bounds are restricted
    (ATOMIC FAIR ROUNDS), and their safety is proved, not assumed. Also, the generic grid engine
    (`assemble`, 10 grid variants) tells every program the grid's sides, and its frames leak the
    position. Its docstrings (`:1455`, `:1830`) say "uniform in the two sides"; no PROVED row is
    on it. *Fix:* add `multiplicity: weak` for oblivious-exploration to the generator, correct the
    docstring, and drop `a b` from the grid compute.

Not an issue, but worth a line. The 18 `exploration` variants carry `faults := .strongByzantine`,
`crashes := 0`, `timing := .async`, the level-0 defaults on axes the family ignores. The engine
reads them as fault-free (`AtMostFaulty 0`, `GraphAgents.lean:2176`) and as fair rounds. The 18
PROVED rows there mean what they say: memory bounds and impossibilities, with upper bounds proved
against every fair schedule, which is stronger. Only the record is misleading.

**Totals.** (i) 7 PROVED rows (+1 restricted). (ii) 29 distinct PROVED rows (items 4–7: 4 + 22 + 3 + 3,
less the 3 `disk_byzantine_f2f` rows counted in both 5 and 6). (iii) none today.

---

## 1. Engine semantics of every occurring value

Each value that occurs in a generated variant is classified **(a)** own semantics, **(b)** read
as another value, **(c)** ignored (used only in `axesToAssumptions`, i.e. bookkeeping), or
**(d)** only restricts the admitted instances. The condensed table lists every value that is
not (a) with a consequence; **Appendices A–E** keep the full per-field tables of the five
engine readings, with file:line and quoted code for each entry.

### GraphAgentAxes (92 variants)

Builders: `assemble` 30, `assembleT` 34, `assembleTCounted` 20, `assembleKnown` 3, `assembleCap` 3,
`GraphAgentsDelay.assemble` 4, `.assembleAnon` 1, `GraphAgentsArbitraryLabels.assemble` 3,
`DynamicRing.assemble` 1.

| field = value | builders | class | where / evidence |
|---|---|---|---|
| dynamics = oneInterval, temporal | A, T, K | (b) static | `graphAgentSystem` walks `w.G`; `dynamicExplorationRead` uses `fun _ => w.H` |
| dynamics = oneInterval, temporal | Cap, DR | (a) | `RoundGraphsOk`, `GraphAgentsDynCap.lean` |
| direction = directed | all | (b) undirected | port graph with reverse ports; `GraphAgents.lean:183` |
| count | all | (d) | `:1678`, `:1779` |
| ids = unique | T, TC, A, K | (a), with labels = a permutation of `{0..k-1}` | `LabelsOk` `:1725`; counted in memory only in TC and Cap |
| ids = unique | AL | (a) arbitrary labels | `GraphAgentsArbitraryLabels.lean` |
| ids = homonymous | T | (a), with the same small label space | |
| algorithm = randomized | all | (b) deterministic | `:184-186` ("the repository has no probability layer") |
| faults = crash | T, TC | (a) | `ExecOk` `:2176` |
| faults = weak/strongByzantine, crashes = 1 | T, TC | (a), but a faulty agent's position is unconstrained (teleport) | `ExecOk` `:2181-2190` |
| faults = strongByzantine, crashes = 0 | A, K (exploration) | (b) none | `AtMostFaulty 0` |
| communication = none / local | all | (a) | `Silent` `:1475` |
| communication = global | T, TC | (b) local | `:187-192` |
| communication = global | Cap | (a) | |
| communication = hHop | TC | (b) local | `:187-192` |
| timing = sync | all | (a) | `IsFSync` |
| timing = async | all | (a), but as fair atomic rounds with empty rounds | `:1883`; time unbounded (item 8) |
| nodeMemory = whiteboard | T | (b) adversary-written, read-only | `ExecOk` requires the board to be 0 only for `.none` |
| nodeIds = labelled | all | (c) | not in the view |
| topology | all | (d) | `TopologyOk` `:1664` |
| initial | all | (d) | `InitialOk` `:1685` |
| orientation = oriented | TC | (c) | |
| knowledge = boundN | A, K | (a)/(d) | |
| knowledge = map, nDelta, known | — | (c) | |
| markers, advice, help ≠ none | A | (c) | |
| marking = none, appearance = initial, connectivity = free | all | (c) for non-BHS/collab families | constant |
| termination | A, K (exploration) | (a) | |
| termination | other families | (c) | `.terminate` moves like `.stay`; `AgentsRound.lean:431` |
| graphSize = countable, locallyFinite | all | (b) finite | `Fin n` nodes |
| start = delay | A, T, TC, K, Cap | (b) simultaneous under sync | |
| start = delay | D, DA | (a) | `IsDelayedFSync` |
| team | T | (d) | `TeamOk` `:1693` |

### GraphRobotAxes (38) and GatherAxes (7)

| field = value | builders | class | where / evidence |
|---|---|---|---|
| scheduler = async | `assemble` (15 variants) | (b) fair atomic rounds | `Scheduler.holdsRun .async`, `GraphRobots.lean:326` |
| scheduler = async | LuminousRingAsync, LuminousRingPhi2 (4) | (a) real ASYNC | plan at Look, applied at Move |
| scheduler = ssync, fsync | all | (a) | |
| visibility = phi1, phi2, phi3 | `assemble`, Luminous* | (a) | |
| visibility | oblivious ring, ObliviousGridFull | (c) whole view, as in the papers | documented `:2045` |
| chirality = none, common | all | (a) | frames per robot per round, or restricted to rotations/translations |
| memory = both, none | all | (a) | `alg.states = 1` everywhere (item-28 fix confirmed) |
| multiplicity = strong | oblivious ring | (a), but the survey's model is weak (item 15) | `multiplicityReading` `:2059` |
| exclusivity = exclusive | oblivious ring | (b) a filter on the adversary's runs | `obliviousRingEnv` `:2185` |
| exclusivity = towers | LuminousTorus* | (b) exclusive | |
| opacity = transparent | LuminousTorus phi2 | (b) opaque | |
| movement = nonRigid | RingDeploymentTeam | (b) rigid | documented |
| chirality = none | RingDeploymentTeam | (b) oriented | |
| faults = crash, crashes = 1 | `assemble` | (a) | crashed robot frozen and visible |
| algorithm = randomized | `assemble` | (b) deterministic | |
| start = designated, towerFree, arbitrary | all | (a) | `admits` `:2011` |
| topology = grid, triangular, ring | `assemble` | (a), but the program receives `a b` / `n` | `compute` signature; grid frames leak the position |
| body, ids, dynamics, direction, planeVisibility | all | (c) | constant |
| GatherAxes: every field | all | (a) or (d) | no defect found |

### PlaneAxes (63)

Builders: `assembleT` 63, `PlaneArbitraryLights.assembleT` 4.

| field = value | class | where / evidence |
|---|---|---|
| scheduler = async | (a) event runs: separate L/C/M, stale snapshots, robots seen mid-move | `Plane.lean:3221` `if axes.EventAsync`; `PlaneEventModel.lean:80-111`; no survey model sets `atomicAsync` |
| scheduler = ssync, fsync, sequential | (a) | |
| memory | (a) the lights are the only memory; FSTA sees its own light, FCOM the others' | |
| algorithm = randomized | (b) deterministic | `compute := fun _ snap => …` `:1762` |
| frames | (a), self-inconsistent per Look; `unit = fixed / known` honoured | |
| movement = nonRigid 1, rigid | (a) | δ = 1 is a global length; instances at every scale |
| visibility = limited 1 | (a), but `V` is unknown to the robots (item 12) | `SeesLimited`, `Robots.lean:202` |
| opacity = opaque | (a) | `SeesOpaque`, `SeesFat` |
| multiplicity | (a) | |
| body = fat | (d), plus opacity: no movement semantics (discs pass through each other) | |
| faults = crash, crashAllButOne | (a) | |
| faults = byzantine | (a) in round runs; read as crash in event runs (`:2758`; no ASYNC Byzantine variant exists) | |
| ids = homonymous 1 | (c) | `:1296` |
| keepLight, terminate | (a) in event runs | |

### SearchAxes (57) and MTAxes (28)

| field = value | class | where / evidence |
|---|---|---|
| communication = f2f | (a): co-location required; no relay | `FaceToFace`; `NewsReaches` `Search.lean:1096` |
| communication = sr, wireless | (a) | |
| faults = crash | (a) | |
| faults = byzantine | (a) for messages only; robots move as programmed; with f2f the channel is checked in one run only (item 6) | `:1070`, `:1088`, `:1103` |
| faultsBudget = 1 | (a), but fixed at 1 (item 5) | |
| randomness = randomized | (a) on every outcome (fix confirmed) | `:1484-1505`, `RandomCausal` `:1557` |
| speeds = distinct | (a); (b) all speeds 1 on the disk for the queen/fetch goals | `distinctSpeedRange` `:1185` |
| domain | (a) or (d); `graph` read as any point set (G-P3); `triangleBoundary` fixed to the equilateral triangle | `:1314` |
| exits = two | (a) only for the designated exit (item 13) | `Found` `:893` |
| goal = fetch | (b) search | known, DEGENERATE |
| goal for patrolling and chauffeuring; `written`; `oneWay` off the circle | (c) | |
| MT, all fields | (a); capture must be simultaneous | |

### Small engines

| type | field = value | class | note |
|---|---|---|---|
| BlackHole | every value | (a)/(d) | real async adversary; three markings distinct; `eventual` sync only |
| Broadcast | dynamics = oneInterval | (a) | adaptive connected spanning subgraph each round |
| Broadcast | topology | (d) | |
| CollisionFree | every value | (a)/(d) | vision, delay, pebbles, coverage all modelled |
| Decide, EnergyDelivery | every value | (a)/(d) | |
| UD | timing = async | (b) atomic semi-sync in `assemble`/`assembleK`; (a) in `UniformDeploymentAsync` | item 2 |
| Matter | algorithm = randomized | (c) | `Randomness.rule` never used |
| Matter | orientation = direction, full | (b) none (re-chosen each round) | `MatterEnv` line 1244 |
| Matter | scheduler = weak | (b) fair SSYNC | `holdsRun_of_fair` |
| Matter | scheduler = strong | (b) sequential | |
| Matter | memory = constant | (a) state only, with no neighbour flags | |
| Matter | connectivity = mayDisconnect | (b) bound chosen by the program | |
| Matter | space = threeD | (d) no instance admitted (vacuous) | |
| Matter | connectivity = connected (centralised transformations) | (c) | |

---

## 2. Generator defaults

The complete table — 163 rows: every axes type, defaulted field and default value, with the
variants and families it occurs in and the PROVED rows of each — is
`search/assumption-audit/step2.md`. Summary:

* **Plane** (`PLANE_DEFAULTS`): every default is the level-0 value (fat, async, oblivious, no
  frames, non-rigid, no multiplicity, limited, opaque, Byzantine, deterministic, anonymous).
  Only 3 variants leave `faults` unrecorded (gathering `byzantine_ssync`, `byzantine_fsync`;
  mutual-visibility `byzantine`), and the survey's titles say "Byzantine" there.
* **Search** (`LEVEL0["search"]`): level 0 everywhere.
  - Exception: chauffeuring gets `faults := .byzantine`, budget 1 (level 0 of the model), while
    its survey text has a *crashed* robot to carry and no faulty robot among the movers.
  - The family defaults `linear-search: rays/evacuation`, `patrolling: graph` and
    `chauffeuring: equal/any` are level 0 of the family axes.
* **Graph agents.**
  - **Level 0 by default:** `LEVEL0["graphagents"]`, except `appearance = initial` and
    `connectivity = free` (documented: the engine implements only these).
  - **Stronger than level 0, from the family tables `GRAPH_FAMILY_DEFAULTS`:**

    | default | where |
    |---|---|
    | `faults := none` | 44 variants: rendezvous, collaborative-exploration, treasure-hunt, bfs/le/mds/mis/mst/subgraph, decontamination, dynamic-exploration |
    | `count := k-le-n` | 14 variants |
    | `ids := unique` | collaborative-exploration, 11 variants |
    | `initial := rooted` | collaborative-exploration, 11 variants |
    | `initial := dispersed` | gathering-graphs, 5 variants |
    | `timing := sync` | treasure-hunt, 6 variants |

  - **Every one of these is on an axis the family's survey entry lists in `ignore_axes`**, so the
    survey itself says the axis does not vary in the family; the defaults are the sources'
    standard setting and justified.
  - Two "above level 0" flags are only renamings: gathering-oblivious-graphs `order = arbitrary`
    (survey `any`) and decontamination `knowledge = none` (survey `unknown`).
  - The `GRAPH_OVERRIDES` termination values are justified by the variants' goals.
* **Graph robots** (`GRAPHROBOT_DEFAULTS`).
  - **exploration-luminous** gets `multiplicity strong`, `body point`, `opacity transparent`,
    `movement non-rigid` and `exclusivity towers` on axes outside its model. They are justified:
    the survey's Look "sees … the multiset of colours of the robots on each [node] (so it sees
    towers)", i.e. strong multiplicity.
  - **oblivious-exploration** gets `multiplicity := strong`, which is **stronger than the survey**:
    "a snapshot showing which nodes hold no robot, one robot or a tower" is weak multiplicity
    (item 15; safe for its PROVED rows, all lower bounds). `faults := none` is on an ignored axis
    and justified.
  - **ring-deployment**: `topology ring` and `goal terminating` are fixed by the family.
  - The start policies (`GRAPHROBOT_START`) are documented with the sources' sentences.
* **Matter**: the defaults are level 0 of the family axes (`rotation`, `3d`) or fixed by
  `MATTER_FIXED`; `faultBudget = 0` matches the recorded `none`.
* **No survey axis at all** (generator choices): the fault budgets (1 where faults are present;
  item 5), `start` policies, `PlaneAxes.unit` and the program extensions (routed per variant with
  the source's sentence), `connectedGatheringStart`, `crashAllButOne`, the `recorded`/`written`
  bookkeeping, and the source exclusions and classes (`SOURCE_EXCLUSIONS`, `SOURCE_CLASSES`).
  These are documented per variant with the source's words, and none is stronger than its source.

**Defaults stronger than level 0 that the survey does not justify:** only
oblivious-exploration `multiplicity = strong` (5 variants; safe for the current rows) and
chauffeuring `faults = byzantine` (3 variants, 0 PROVED rows; an absurd level-0 default, not a
strong one).

---

## 3. The cross-product: PROVED rows × (b)/(c) values or unjustified defaults

Produced by `cross.py`, with exact builder matching. Every row was checked against the row's
tracker entry, and the top items against the theorem as well.

| value (engine reading) | PROVED rows in variants carrying it | verdict |
|---|---|---|
| GraphAgent `timing = async` (fair rounds) | 18: dispersion `async` lb ×2; exploration perpetual, stop, known_n, trees_* (16) | **safe.** The time lower bounds use the sync distance argument (`any_uniformTimeLower`, `AsyncTimeLower.lean:236`) or real impossibilities (`StopImpossible`); the upper bounds are proved for every fair schedule; memory rows do not depend on time |
| `direction = directed` (undirected) | dispersion `directed` ub ×1, lb ×1; `directed_hop` lb ×1 | **ub affected (item 1)**; lbs safe |
| `faults = weak/strongByzantine` (teleport) | gathering-graphs `weak_byzantine` lb ×1; 5 restricted dispersion lbs | **safe.** Hirose: the Byzantine agent stays on the node after the good one's on the 3-ring, one edge per round (`HiroseImpossibility.lean:393-417`); dispersion: the time lbs use the fault-free run |
| `strongByzantine, crashes = 0` (= none) | exploration ×16 | safe; cosmetic |
| `communication = global / hHop` (local) | dispersion `global` lb, `directed_hop` lb | (ii), item 4 |
| `nodeIds = labelled` (ignored) | collaborative `tree_silent` ub ×1, lb ×1, opt ×1 | ub safe; **lb and opt affected (item 3)** |
| `orientation = oriented` (ignored) | dispersion `grid_oriented` lb, `crash_grid_oriented` lb | (ii), item 4 |
| `graphSize = locallyFinite` (finite) | 3 restricted rendezvous ub | qualified already (restricted) |
| GraphRobot `scheduler = async` on `assemble` (atomic) | oblivious-exploration lb ×7 | safe (lower bounds against a weaker adversary) |
| GraphRobot `exclusivity = exclusive` (run filter) | oblivious-exploration lb ×3; 2 restricted ub | lbs safe; the ubs prove safety themselves and are qualified |
| GraphRobot `multiplicity = strong` vs the survey's weak | oblivious-exploration lb ×12 | safe (robots more capable) |
| GraphRobot `topology = triangular` (program gets `a b`) | `triangular…phi2` ub ×1, lb ×2, opt ×1 | **safe.** `lightAlg`'s `compute _ _ st v` ignores the sides (`TriangularLights.lean:693`) |
| UD `timing = async` (atomic) | `static_ring` rows 1, 2, 7, 8 (ub halves) | **affected (item 2)**; lb halves safe |
| UD tokens fixed (not an axis) | `dynamic_ring_exact` ×3 | (ii), item 7 |
| Search `byzantine` + f2f | `disk_byzantine_f2f` lb ×2, ub ×1 | (ii), item 6 |
| fault budget 1 vs general `f` | 22 rows (ub 7, lb 13, opt 2) | (ii), item 5 |
| Plane `algorithm = randomized` | 2 restricted (scattering lb "DETERMINISTIC ONLY", pattern-formation TEAM 2) | already qualified |
| Plane `ids = homonymous` (ignored) | 1 restricted lb (gathering `homonymous`) | qualified; check it when re-booking |
| Matter (every defect of item 14) | `stationary_chirality` lb ×1 | safe (symmetric-pair argument) |

---

## 4. Odd combinations

* **Single-agent exploration with `strongByzantine` / `crashes = 0` / `async`.** Fault-free in
  the engine (`AtMostFaulty 0` makes `F = ∅`) and fair atomic rounds. The 16 PROVED rows (memory
  bounds, the stop impossibility, `known_n`) mean what they say; the upper bounds hold for every
  fair schedule. Only the record is misleading: the generator should default an axis the family
  ignores to the value the engine actually uses (`none`), as `GRAPH_FAMILY_DEFAULTS` already does
  for other families.
* **`algorithm = randomized`.** There is no probability space anywhere except linear-search, where
  the fix is confirmed (per-outcome speed bound and causality). In graph agents, graph robots, the
  plane and matter, randomized is deterministic. Today only qualified rows exist there:
  scattering lb "DETERMINISTIC ONLY", the pattern-formation TEAM-2 ub, and STATED rows.
* **Byzantine variants with PROVED rows.** Graph agents: teleporting faulty agents, but no
  PROVED proof uses it. Search: message-only Byzantine robots plus the f2f one-run channel
  (item 6). Plane: the Byzantine rows are in round runs (SSYNC/FSYNC), where Byzantine is
  implemented.
* **Plane ASYNC.** No round runs remain under an ASYNC label. Event runs have separate
  Look/Compute/Move, stale snapshots and mid-move visibility. The old round reading survives only
  in theorems named `…_ssync` or marked superseded.
* **Plane opacity, multiplicity, rigidity, unit.** All implemented. **Limited visibility:**
  implemented, but the radius is unknown to the robots (item 12).
* **Search communication:**
  - f2f needs co-location and has no relay;
  - sr: senders reach non-senders instantly at any distance;
  - wireless is instant and global.
  - Faults are chosen by the adversary after the algorithm; crashed robots move but are silent;
    Byzantine robots lie but move as programmed.
* **Programmable matter.** See item 14. The `activation` field occurs in one definition; the
  other 30 take the default `.adversarial`.

**Known items, re-checked.**

| item | status | evidence |
|---|---|---|
| dispersion dynamic variants | **fixed** | `assembleCap`, `RoundGraphsOk` |
| rendezvous start delay | **fixed** | `GraphAgentsDelay`, `IsDelayedFSync` |
| luminous light-only memory | **fixed** | `alg.states = 1` in every GraphRobots algorithm type; the Luminous* engines have no state type |
| randomized search speed and causality | **fixed** | `Search.lean:1484-1505`, `:1557` |
| identifiers counted in dispersion memory | **fixed** | `assembleTCounted` `labelCharge` |

Caveats on the fixes:
- **Luminous memory:** `CircleUniformAlgorithm.Admissible` (`RingDeploymentTeam.lean:124`) lacks
  `states = 1`; this does not matter for the one variant, whose `memory = none`.
- **Randomized search:** the fix is sound only for one robot with equal speeds; `RandomCausal`
  has no channel.
- **Identifiers:** dispersion `dynamic_ring` is deliberately excluded.
- **"Dynamic graphs that never changed"** is fixed for dispersion and the dynamic ring only
  (item 10).
- **"Global read as local"** remains in `assembleT`/`assembleTCounted` (items 4, 11).

---

## 6. What I did not check

I did not read the papers. A statement such as "the sources give `V`" (item 12) or "the argument
carries over" (items 3, 4, 6, 7) rests on the survey text, the trackers and the proofs' own
docstrings, not on the sources.

I verified these theorems myself:
- the dispersion async and Byzantine time lower bounds;
- the Hirose impossibility (the Byzantine agent's path);
- the triangular solver (it ignores the sides);
- the Leonardos f2f solver;
- the static-ring rows and their caveats;
- the directed-dispersion row.

The other entries of §1 are from five engine readings (Appendices A–E), each quoting code. I
spot-checked their key claims: `Timing.predicate`, `TimeBound`, `ExecOk`, the
`GraphAgents.lean:183-192` documentation, `multiplicityReading`, and the plane event switch.
I did not re-derive every file:line.

I did not check:
- whether the frames of the plane model (re-chosen at every Look) are stronger than the
  individual sources' fixed frames, for the plane lower-bound rows (gathering, mutual-visibility);
- the 68 restricted rows beyond the ones named, or the 260 vacuous rows;
- the families without generated axes (the 3 `model_*` with parameters, exploration-recolourable,
  map-construction, online-exploration);
- whether any PROVED proof takes the `¬ timeBounded` branch outside dispersion and exploration;
- whether the `Ω(kn)` moves lower bounds of uniform deployment use simultaneous activations.

Row counts are from the trackers as they stood at the last run (with the uncommitted item-32
change). Re-run `search/assumption-audit/axes_table.py` and `cross.py` after any re-booking.

---

## Appendices A–E: the full engine tables

The five readings below are kept verbatim (headings demoted), each from a separate read-only pass over the engines with quoted code; line numbers refer to the working tree of 12 Nov 2026. Where a reading disagrees with sections 3 and 5 above, the main text is the checked one (e.g. Appendix D says "no Byzantine lower bound is proved yet", but rows 102–103 of the evacuation tracker are; see item 6).

### Appendix A — GraphAgentAxes

#### Audit: does the graph-agent engine give semantics to every axis value? (`GraphAgentAxes`)

Read-only audit, 12 Nov 2026. Repo `../Lean`, files under `MobilityMatters/`.
Variant/builder data: `search/assumption-audit/axes.json` (92 `GraphAgentAxes` variants).

Builder abbreviations:
* **A**: `GraphAgents.assemble` (`Assemble/GraphAgents.lean:2894`). This is the legacy per-team program. Its `compute` sees `others : Fin k → Option Mem`, so agent indices leak to the program, and the program knows `k` through its type.
* **K**: `assembleKnown` (`:3047`). This is `withBound (A)` when `knowledge = .boundN` and `A` otherwise.
* **T**: `assembleT` (`GraphAgentsTeam.lean:137`). This is `assembleUniform`: one index-free program for every team (`collapseView`, `:31`), wrapped in `withBoundFixed` when the knowledge is `.boundN`.
* **TC**: `assembleTCounted` (`GraphAgentsTeam.lean:220`). This is T plus `labelCharge`, which adds ⌈log₂ k⌉ bits to a program that reads labels.
* **Cap**: `assembleCap` (`GraphAgentsDynCap.lean:397`). This is the dynamic engine with hard-coded capabilities.
* **D / DA**: `GraphAgentsDelay.assemble` / `assembleAnon` (`GraphAgentsDelay.lean:129/140`). Same as AL / A, but runs are `IsDelayedFSync`.
* **AL**: `GraphAgentsArbitraryLabels.assemble` (`GraphAgentsArbitraryLabels.lean:36`). Same as A, but labels are positive and unbounded.
* **DR**: `DynamicRing.assemble` (`DynamicRing.lean:610`). A hand-built model. **It takes no axes**: every field is unread there, and the semantics are hard-coded.

Classes:
* **(a)** has its own semantics;
* **(b)** read as another value;
* **(c)** ignored;
* **(d)** only filters the admitted instances.

"Bookkeeping" means `*Assumptions`/`axesToAssumptions` (`GraphAgents.lean:1055–1250`), which is class (c).

##### The shared core (quoted once)

These definitions are used by A/K/T/TC/D/DA/AL (Cap and DR have their own engines).

```lean
-- GraphAgents.lean:1474  (the ONLY axis read for program admissibility)
def GraphAgentProgram.Admissible (axes) (p) : Prop := axes.communication = .none → p.Silent
-- GraphAgentsTeam.lean:69  (same for uniform programs)
def GraphUniformProgram.Admissible (axes) (u) : Prop := axes.communication = .none → u.Silent

-- GraphAgents.lean:1777
def InstanceOk (axes) (w) : Prop :=
  CountOk axes.count w.team w.n ∧ axes.ids.admits w.labels ∧ LabelsOk w.team w.labels ∧
  GoodCountOk axes.faults w ∧ InitialOk axes.initial w.start ∧ TopologyOk axes.topology w.H ∧
  (axes.topology.connected → w.H.Connected) ∧
  (axes.direction = .undirected → ∀ u v, w.H.Adj u v → w.H.Adj v u) ∧
  TeamOk axes.team w.team w.n ∧ graphSizeOk axes.graphSize w

-- GraphAgents.lean:1883
def Timing.predicate : Timing → RoundSchedule ι → Prop
  | .sync => IsFSync
  | .async => fun σ => σ.Fair

-- GraphAgents.lean:2176  ExecOk = fault model ∧
    (axes.nodeMemory = .none → ∀ t v, (e.adv t).board v = 0) ∧
    (axes.start = .simultaneous → e.sched 0 = Set.univ) ∧ (black-hole clause)

-- GraphAgents.lean:2700  graphTask: ∀ e, Timing.predicate axes.timing e.sched →
--   e.conf 0 = initialConf .. → ExecOk axes goal w h e → read e
-- GraphAgents.lean:1489  graphAgentSystem: labelledAgentSystem on the FIXED port graph w.G
```

The engine (`Graphs/AgentsRound.lean:405–431`) also has these properties:
* The whiteboard is in the **adversary's** per-round `AgentEnv`. The agents only read it (`:56–63`: "the agents only **read** it ... A model in which the agents write on the whiteboards ... is not the one formalised here").
* `.terminate` has the same move as `.stay` (`| .terminate => (c i).1`, `:431`). Nothing freezes a terminated agent or marks it.

##### Tables

###### dynamics

| value | builder(s) | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.static` (82) | A, K, T, TC, D, DA, AL | (a) | `GraphAgents.lean:1489` | `graphAgentSystem` = `labelledAgentSystem … w.G`, a fixed graph | correct |
| `.oneInterval` (9) | **A**: exploration:dynamic_ring, temporal_offline, dynamic_labelled; treasure-hunt:dynamic | **(c)** | no branch on `axes.dynamics` in `GraphAgents.lean` | the module docs say "the graph of the instance does not change from one round to the next: the value `static` … is the one the engine can express" (`:1478ff`, header `:181–186`) | the graph never changes |
| `.oneInterval` | **T**: dynamic-exploration:v_1_interval | **(c)** | `GraphAgents.lean:2281` | `dynamicExplorationRead … Survey.DynamicExploration.Goal (fun _ => w.H) …`. Its docstring says "the temporal graph of the goal is the constant one" | static in both the run and the goal |
| `.oneInterval` | Cap: dispersion:dynamic, dynamic_global, dynamic_ring | (a) | `GraphAgentsDynamic.lean:45`, `GraphAgentsDynCap.lean:212–217` | `RoundGraphsOk … \| .oneInterval => ∀ t, (G t).Connected`, with moves through absent edges blocked (`capMove`) | **fixed item confirmed** |
| `.oneInterval` | DR: dynamic-exploration:ring | (a), hard-coded | `DynamicRing.lean` `snapshot`, `Deletion` | one edge of the cycle deleted per round | axes not read |
| `.temporal` (1) | **T**: dynamic-exploration:temporal | **(c)** | `GraphAgents.lean:2281` | same constant graph `fun _ => w.H` (`.perpetual` arm) | static |

###### direction

| value | builder(s) | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.undirected` (87) | all but DR | (d), and inherent | `InstanceOk` `:1786` | `axes.direction = .undirected → symmetric H` | the port graph is undirected anyway (`compat_undirected`, `:1857`) |
| `.directed` (5) | TC: dispersion:directed, directed_hop; A: exploration:directed_pebble, directed_labelled; K: exploration:directed_pebble_known_n | **(b) read as `undirected`** | `:1786`, `:1857` | for `.directed` the clause is just vacuous. `PortGraph` has `rev` and `rev_spec : nbr (nbr v p) (rev v p) = v` (`AgentsRound.lean`), and the view carries `arrival := G.rev`, so every edge can be walked back | no one-way edges exist in any instance |

###### count

| value | builder(s) | class | where | evidence |
|---|---|---|---|---|
| `.kLeN` (38) | T, TC, Cap | (d) | `:1678`, `:1779` | `\| .kLeN => Graphs.AtMostNodes k n` (`1 ≤ k ∧ k ≤ n`) |
| `.any` (54) | A, K, T, D, DA, AL | (d) | same | `AnyCount k n := 1 ≤ k` |

###### ids

| value | builder(s) | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.anonymous` (36) | all except DR | (a) | `visibleLabel` `:1607`, `initialConf` `:1620` | `\| .anonymous => none` | T/TC strip indices (`collapseView`). In **A** the indices leak through `others : Fin k → Option Mem`, but every A/K/DA variant has `communication = .none` (Silent), so there is no current impact |
| `.unique` (55) | A, T, TC, Cap | (a) + (d) | `:1607`, `:1725`, `:1781` | `LabelsOk team labels := ∀ i, labels i < team`, together with injectivity | **the labels are a permutation of {0,…,k−1}** (see S3) |
| `.unique` | D, AL (rendezvous) | (a) + (d) | `ArbitraryLabels.lean:21–32` | `(∀ i, 0 < w.labels i)`, with no upper bound | fixes the {0,1} label space for rendezvous; the `_bounded_labels` models still use A |
| `.homonymous` (1) | T: gathering:homonymous | (a) | `:1607` | `some (w.labels i)`, labels < team, repeats allowed | — |
| memory | A, T, K, D, AL | label free | `programBits` doc `:2789`; `instanceBits` `:2860` | the label is not counted | TC and Cap(`counted=true`) charge `Nat.clog 2 k` (**fixed item confirmed**). Cap `dynamic_ring` has `counted=false` on purpose (`COUNTED_IDS_EXCLUDED`, `proof/dispersion-dynamics.md` §9) |

###### algorithm

| value | builder(s) | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.deterministic` (89) | all | (a) | `GraphAgentProgram.compute` is a function | `Execution.unique` (`Common/Round.lean`) | — |
| `.randomized` (3) | **T**: dispersion:more_agents, anonymous_randomized; **K**: exploration:randomized | **(b) read as `deterministic`** | never read outside bookkeeping (grep `axes.algorithm` gives no hit in `Assemble/GraphAgents*`) | the header says "the engine is deterministic … the repository has no probability layer" (`:197–200`). `compute : … → Fin states × … × AgentAct` has no coin and no probability space | anonymous deterministic agents at one node cannot split, so the model's answers differ from the survey's |

###### faults / crashes

| value | builder(s) | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.none`, crashes 0 (65) | A, K, T, TC, D, DA, AL; Cap; DR | (a) | `ExecOk` `:2180`; `GoodCountOk` `:1738` | `\| .none => NoFaults e` (`∀ t i, FollowsStep t i`); `faults = .none → goodCount = team` | Cap uses `NoFaults` unconditionally (`CapExecOk` `DynCap:212`) |
| `.crash`, crashes 1 (3) | TC: dispersion:crash, crash_grid, crash_grid_oriented | (a) | `:2181–2183`; `Common/Faults.lean:146` | `∃ d : CrashData e, AtMostFaulty axes.crashes d.crashed ∧ (crashed ∉ good)`. `CrashesAt`: follows the algorithm, then is frozen forever and stays visible | correct |
| `.weakByzantine`, crashes 1 (4) | TC: dispersion:byzantine, byzantine_ring, byzantine_grid; T: gathering:weak_byzantine | (a) with a caveat | `:2184–2188` | `∃ F, AtMostFaulty axes.crashes F ∧ (∀ t i, i ∉ F → FollowsStep) ∧ (∀ t i, reportedLabel e t i = visibleLabel …)` | **faulty agents may teleport**: nothing constrains `e.conf (t+1) i` for `i ∈ F`, so a faulty agent is not bound to move along a port (S7) |
| `.strongByzantine`, crashes 1 (2) | TC: dispersion:strong_byzantine; T: gathering:byzantine | (a) with the same caveat | `:2189–2192` | as above, with no label constraint | teleporting, as above |
| `.strongByzantine`, **crashes 0** (18) | A/K: all 18 exploration variants | **(b) read as `.none`** | `:2189`, `Common/Faults.lean:90` | `AtMostFaulty 0 F := F.Finite ∧ F.ncard ≤ 0`, so `F = ∅` and every agent follows the algorithm | harmless (lone agent, survey records no fault). The value comes from the generator's level-0 default |

###### communication

| value | builder(s) | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.none` (50) | A, K, T, TC, D, DA, AL | (a) | `:1474`, `Team:69` | `axes.communication = .none → p.Silent`. `Silent`: `compute D s snap = compute D s (forgetOthers snap)`. The count of co-located agents stays in `extra` | only `compute` is constrained: the **output channel** can still read the co-located lights (gathering:weak_byzantine and byzantine have `none` and read `flagOf output`). Low impact |
| `.none` | DR | hard-coded | `DynamicRing.View` | counts at the node and on ports only | — |
| `.local` (34) | T, TC | (a) | `AgentsRound.lean:405ff` | `others` = the lights at the same node | engine default |
| `.local` | Cap | (a) via `caps` | `DynCap:146` | — | the axis is not read; the generator chooses `caps` |
| `.global` (7) | **T**: collaborative-exploration tree_global, tree_async_global, tree_n_agents, graphs_global, large_global; **TC**: dispersion:global | **(b) read as `.local`** | `:1474` / `Team:69` are the only reads | `Admissible` only tests `= .none`. The view (`labelledAgentSystem`) shows co-located agents only. The header says "the environment cannot widen it" (`:202–206`) | — |
| `.global` | Cap: dispersion:dynamic_global | (a) | `DynCap:166–169` | `global := if caps.global then Finset.univ.val.map …` | correct |
| `.hHop` (1) | **TC**: dispersion:directed_hop | **(b) read as `.local`** | same | same | also directed, so read as undirected (see direction) |

###### timing

| value | builder(s) | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.sync` (66) | A, K, T, TC, AL, Cap | (a) | `:1883` | `\| .sync => IsFSync` (`∀ t, σ t = univ`) | — |
| `.sync` | D, DA | (a) as delayed FSYNC | `Delay:39`, `:62` | `IsDelayedFSync σ := ∃ wake, ∀ t i, i ∈ σ t ↔ wake i ≤ t` | **fixed item confirmed** (rendezvous) |
| `.async` (26) | A/K: 16 exploration, rendezvous:async_anonymous; AL+A: rendezvous:async; T: collab tree_async_*, decontamination ×3; TC: dispersion:async | **(b) read as fair atomic rounds** | `:1883`, `graphTask` `:2700` | `\| .async => fun σ => σ.Fair` (`∀ a t, ∃ t' ≥ t, a ∈ σ t'`). The tasks use `Timing.predicate` only. `Timing.holds` (with the async trace) is unused and implied by fairness anyway (`Timing.holds_iff`) | each activation is one atomic Look–Compute–Move. There are no agents inside edges, no stale snapshots, and no meeting inside an edge (`rendezvous` read only meets at nodes, `:2468`). **Time is unbounded under every algorithm** (S2) |
| `.async` | collaborative-exploration (moves measure) | (a) for its measure | `CollaborativeExploration.lean:42–58` | `sequential e` plus counting activations | the moves measure is sound; `time` is still affected by S2 |

###### nodeMemory

| value | builder(s) | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.none` (90) | all | (a) | `:2193`, `Dynamic:107`, `DynCap:215` | `(axes.nodeMemory = .none → ∀ t v, (e.adv t).board v = 0)` | — |
| `.whiteboard` (2) | **T**: collaborative-exploration tree_whiteboards, tree_async_whiteboards | **(b) read as an adversary-written, read-only register** (no more power than `.none`) | `:2193`; `AgentsRound.lean:56–63` | the board is `(e.adv t).board`, chosen by the adversary in every round. `move` never changes it, and the agents cannot write it | a program can only ignore it |

###### nodeIds

| value | builder(s) | class | where | evidence |
|---|---|---|---|---|
| `.anonymous` (80) | all | (a), trivially | the view has no node name | — |
| `.labelled` (12) | **T**: 9 collaborative-exploration variants; **A**: exploration:directed_labelled, dynamic_labelled, treasure-hunt:labelled | **(c) read as anonymous** | no read (grep `axes.nodeIds` only hits `CollisionFree.lean` and `Decontamination/Proofs.lean`) | `AgentSnap` fields: entry, degree, arrival, own, others, board, extra. There is no node label. The header (`:216–220`) says "the view … carries … no label of the node" |

###### topology

| value | builder(s) | class | where | evidence |
|---|---|---|---|---|
| arbitrary / tree / ring / grid / hypercube / bipartite | all (not DR) | (d) | `TopologyOk` `:1664`; `Graphs/Dynamics.lean:140–186` | `IsRing := Connected ∧ IsRegularOfDegree 2`, `IsGrid := Connected ∧ ∃ a b, G ≃g gridGraph a b`, `IsHypercube := … ≃g hypercube j`, `.bipartite => IsBipartite ∧ Connected` |
| `.bipartite` | T: subgraph-counting:butterflies | (a) in the goal as well | `:2366` | `if axes.topology = .bipartite then butterfliesAt … else trianglesAt …` |
| `.ring` | DR | hard-coded | `cycleGraph (n+3)` | — |

###### initial

| value | builder(s) | class | where | evidence |
|---|---|---|---|---|
| arbitrary / rooted / dispersed | all except DR | (d) | `InitialOk` `:1685` | `ArbitraryStart := True`, `Rooted := ∀ a b, pos₀ a = pos₀ b`, `Dispersed := Injective pos₀`. The start is the instance's (`initialConf`, `:1620`) |

###### orientation

| value | builder(s) | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.unoriented` (89) | all | (a), trivially | ports are numbered freely | — | — |
| `.oriented` (3) | **TC**: dispersion:grid_oriented, crash_grid_oriented, byzantine_grid | **(c) read as unoriented** | never read (grep `axes.orientation` gives no hit in the graph-agent engine) | `IsGrid` constrains `H` only. The port numbering `w.G` is arbitrary. The header (`:221–225`) says "an oriented grid is not yet an instance of it" | in Cap, chirality comes from `caps.chiral` (`PortsChiral`), not from this axis |

###### knowledge

| value | builder(s) | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.none` (84) | all | (a) | — | uniform program | in **all builders** the program receives the instance's degree bound `w.D` (`compute : ∀ D, …`, called with `w.D`). It is an adversary-chosen upper bound on Δ (low) |
| `.boundN` (3) | K: exploration:known_n, randomized, directed_pebble_known_n | (a) | `:3047`; `Team:137` | `\| .boundN => withBound (assemble axes goal)`; the memory is `programBits` of `A_N` (`:2862`) | correct |
| `.known` (2) | **T**: decontamination:trees, hypercube | **(c)** for the agents | only `:2270` | `(axes.knowledge = .unknown → Monotone …)`. The agents get no map. `.known` only *removes* a requirement that never fires anyway | the topology is never given |
| `.none` on decontamination:unknown_monotone | **T** | **wrong default, so the goal is weakened** | `:2270`; `Decontamination/Models.lean:176` | the axes say `knowledge := .none`, but the clause tests `.unknown` | **monotonicity is never required in any decontamination variant** (S4) |
| `.map` (1) | **A**: exploration:temporal_offline | **(c) read as `.none`** | `instanceBits` `:2862` only branches on `.boundN` | header (`:226–232`): "the values `map`, `sod`, `n-delta` and `known` cannot be given to it" | the graph is static too |
| `.nDelta` (2) | **T**: leader-election:known_n_delta, mis:known_n_delta | **(c) read as `.none`** | `Team:137` only tests `.boundN` | `if axes.knowledge = .boundN then … else assembleUniform axes goal` | — |

###### markers / advice / help / marking

| field: value | builder(s) | class | evidence |
|---|---|---|---|
| markers: `.onePebble` (3), `.pebbles` (2) | A: exploration:one_pebble, pebbles, memoryless_pebbles, directed_pebble; K: directed_pebble_known_n | **(c)** | never read (grep `axes.markers` gives no hit outside bookkeeping). The header (`:233–238`) says the view has "[no slot] for a pebble or for advice". The tracker already marks the pebble rows VACUOUS |
| advice: `.labels`, `.ports` (1+1) | A: exploration:designer_labels, designer_ports | **(c)** | never read |
| help: `.advice`, `.pebbles` (1+1) | A: treasure-hunt:advice, pebbles | **(c)** | never read |
| marking `.none`, appearance `.initial`, connectivity `.free` | all | constant | only bookkeeping; the only occurring values are the defaults |

###### termination

| value | builder(s) | class | where | evidence | remarks |
|---|---|---|---|---|---|
| return_/stop/perpetual, exploration | A, K | (a) | `:2419–2423`, `:2466`; `Problems/Exploration.lean:22–72` | `CoversBy ∧ HaltsAt ∧ walk t = walk 0` / `CoversBy ∧ HaltsAt` / `CoversBy`. A perpetual run also measures memory only up to coverage (`coverageMemory`, `:2601`) | "stop" means the position stays constant forever (`HaltsAt`). This is equivalent for a lone agent |
| gathering-graphs | T | (a), repurposed | `:2300` | `.return_` means gathering, `.stop` means terminating gathering with detection, `.perpetual` means gathering with detection | — |
| dynamic-exploration | T; DR | (a) in the goal | `:2283`; DR hard-coded stop | — | the graph is static under T |
| other families (dispersion, collaborative-exploration, decontamination, …) | all | (c) | not read | — | there is no explicit termination at all: `.terminate` moves like `.stay` and leaves no visible trace (`AgentsRound.lean:431`) |

###### graphSize

| value | builder(s) | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.finite` (11) | A, D, DA, AL | (a), trivially | `:1745` | `FiniteGraph := Finite V` | — |
| `.countable` (78), `.locallyFinite` (3) | **D/AL**: rendezvous:labelled_infinite_trees(+_simultaneous); **A**: treasure-hunt:labelled; the rest are defaults | **(b) read as `.finite`** | `:1745`, `:1753` | `World := GraphAgentInstance` with `n : ℕ`, `G : PortGraph (Fin n) D`. `graphSizeOk_of_finite`: "every instance … satisfies the `graph-size` axis" | infinite graphs cannot occur |

###### start

| value | builder(s) | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.delay` (89) with sync | **A, K, T, TC, AL, Cap** | **(b) read as simultaneous** | `:1883`, `:2194` | `IsFSync`: `σ 0 = univ`. `execDelay_of_FSync` (`:2497`) gives a delay of 0 | harmless outside rendezvous (the generator note in `Delay` docstring: other families do not record `start`) |
| `.delay` with sync | D, DA (rendezvous labelled, labelled_trees, labelled_infinite_trees, infinite_degrees, anonymous) | (a) | `Delay:39` | wake rounds chosen by the adversary | **fixed item confirmed** |
| `.delay` with async | A, T, TC, AL | (a), in effect | fairness lets the first activation of an agent come late | — | — |
| `.simultaneous` (3) | AL: rendezvous:labelled_rings_simultaneous, labelled_infinite_trees_simultaneous; A: anonymous_trees_simultaneous | (a) | `:2194` | `axes.start = .simultaneous → e.sched 0 = Set.univ` | redundant under sync, but correct |

###### team

| value | builder(s) | class | where | evidence |
|---|---|---|---|---|
| `.any` / `.kEqN` / `.large` | T (collaborative-exploration) and all | (d) | `TeamOk` `:1693` | `\| .kEqN => k = n \| .large => n ≤ k` |

##### Suspicious findings, ranked by severity

Variants are named `family:lean_variant [builder]`.

**S1. Dynamic graphs never change outside Cap and DR** (high).
* The variants: `dynamic-exploration:v_1_interval`, `dynamic-exploration:temporal` [T]; `exploration:dynamic_ring`, `exploration:temporal_offline`, `exploration:dynamic_labelled`, `treasure-hunt:dynamic` [A].
* `graphAgentSystem` walks the fixed `w.G`. `dynamicExplorationRead` evaluates the goal on `fun _ => w.H`.
* The dispersion fix (Cap) and the dynamic-exploration ring (DR) are correct. These six variants were not migrated.
* The engine needed exists already: `dynAgentSystem`/`RoundGraphsOk` (`GraphAgentsDynamic.lean`).

**S2. `async` is fair atomic rounds, and time is unbounded under every algorithm** (high).
* The variants: all 26 async variants.
* Mechanism: `Timing.predicate .async = Fair` with empty rounds allowed. `TimeBound` asks for the goal by `execDelay e + t` rounds. The adversary activates every agent in round 0 and then idles for more than `t` rounds.
* Consequence: `timeBounded` is false on every nontrivial instance, so every `NeedsOmegaTime*` row is satisfied through the disjunct `¬ timeBounded` (`TeamFromInstance.lean:550–553`), and every O(·)-time row is unprovable. Examples: `dispersion:async` [TC] (`obligation_optimal_time_async`), `rendezvous:async` [AL/A], `rendezvous:async_anonymous` [A].
* There is also no in-edge position and no meeting inside an edge, so ASYNC rendezvous ("cost" = edge traversals) is not the source's model.

**S3. Unique labels are a permutation of {0,…,k−1}** (high for leader election, medium elsewhere).
* Mechanism: `LabelsOk` (`:1725`) together with injectivity.
* Leader election is trivial. The uniform program with `output flag := (own.label = some 0)` and no moves satisfies `Specs.ElectsLeader` from round 0. Under T the label is free in memory, so time and memory are both minimal.
* Affected: `leader-election-agents:no_knowledge`, `known_n_delta` [T]. All of their rows are currently STATED ONLY, so a "proof" could be manufactured.
* The same small label space shapes `gathering-graphs:labelled/weak_byzantine/byzantine`, mis/mst/bfs/subgraph-counting/collaborative [T]. It was fixed only for rendezvous (AL).
* Labels are uncounted in memory in every non-dispersion family (T).

**S4. Decontamination monotonicity is dead code** (medium-high).
* The variant: `decontamination:unknown_monotone` [T] has `knowledge := .none` (`Decontamination/Models.lean:176`).
* `decontaminationRead` (`:2270`) only requires `Monotone` when `axes.knowledge = .unknown`. No decontamination variant carries `.unknown`, so monotone strategies are never required.
* `.known` (trees, hypercube) gives the agents nothing.

**S5. `directed` is read as undirected** (high for exploration, medium for dispersion).
* The variants: `exploration:directed_pebble`, `directed_labelled` [A], `directed_pebble_known_n` [K]; `dispersion:directed`, `directed_hop` [TC].
* The port graph always has reverse ports, and the view gives `arrival = rev`.

**S6. `randomized` is read as deterministic** (high where impossibility follows).
* The variants: `dispersion:anonymous_randomized`, `dispersion:more_agents` [T]; `exploration:randomized` [K].
* There is no probability space. Anonymous co-located deterministic agents cannot separate, so the model makes rooted anonymous dispersion impossible while the survey says it is possible with randomness.

**S7. Byzantine agents may teleport** (medium).
* The variants: `dispersion:byzantine`, `byzantine_ring`, `byzantine_grid`, `strong_byzantine` [TC]; `gathering-graphs:weak_byzantine`, `byzantine` [T].
* `ExecOk` leaves faulty positions unconstrained. The source's Byzantine agent "can choose an arbitrary port when it moves" (Dieudonné et al. 2014, quoted in `Common/Faults.lean:98`).
* The adversary is therefore stronger than the source's: upper bounds may become false, and lower bounds may be unsound.

**S8. `global` and `h-hop` communication are read as local in T/TC** (medium).
* The variants: 5 collaborative-exploration `*_global` [T], `dispersion:global` [TC], `dispersion:directed_hop` [TC]. Only Cap (`dispersion:dynamic_global`) implements global.

**S9. Several axis values are ignored by the view** (medium; several rows are already flagged VACUOUS).
* `nodeIds = labelled` (12 variants) is ignored.
* `orientation = oriented` (`dispersion:grid_oriented`, `crash_grid_oriented`, `byzantine_grid` [TC]) is ignored.
* `markers` / `advice` / `help` (exploration pebble and designer variants, `treasure-hunt:advice`/`pebbles` [A]) are ignored.
* `knowledge = map` (`exploration:temporal_offline`) and `nDelta` (leader-election and mis `known_n_delta`) are ignored.

**S10. Whiteboards are adversary-written and read-only** (medium).
* The variants: `collaborative-exploration:tree_whiteboards`, `tree_async_whiteboards` [T]. Agents can never write, so the whiteboard gives no power.

**S11. Infinite graphs are impossible** (low-medium).
* The variants: `locally-finite`/`countable` all become finite. This matters for `rendezvous:labelled_infinite_trees(_simultaneous)` [D/AL] and `treasure-hunt:labelled` [A].

**S12. Minor points** (low).
* `start = delay` under sync is simultaneous everywhere except D/DA. This is harmless where the survey does not record `start`.
* `.terminate` is the same as `.stay`, so terminated agents are invisible and can resume.
* Under `communication = none` the output channel can still read co-located lights (gathering byzantine variants).
* The program always receives the adversary's degree bound `w.D`.
* In A, agent indices and `k` are visible. There is no current impact, because every A variant is silent or has a fixed team.
* `strongByzantine` with `crashes = 0` (18 exploration variants) is exactly `.none`. This is harmless.

###### Fixed items: confirmed
* Dispersion dynamic variants: Cap implements `RoundGraphsOk` plus the source capabilities.
* Rendezvous start delay: D/DA use `IsDelayedFSync`.
* Identifiers in dispersion memory: TC `labelCharge`, Cap `counted=true`. `dynamic_ring` is deliberately uncounted.

### Appendix B — GraphRobotAxes and GatherAxes

#### Engine audit: GraphRobotAxes and GatherAxes

Read-only audit, 12 Nov 2026. I audited the **working tree**. `Assemble/GraphRobots.lean` has an
uncommitted change (item 32), which makes the terminating goal of `exploration-luminous` read the
configuration (`ObliviousExploration.TerminatingGoal`) instead of a stopped state.

Paths are relative to `MobilityMatters/`.
GR = `Assemble/GraphRobots.lean`; Robots = `Graphs/Robots.lean`; Tri = `Graphs/TriangularGrid.lean`.

##### Builders and the variants they carry

| builder | sub-engine actually used | variants |
|---|---|---|
| `assemble` (GR) | `graphModel` (GR:1395), ring + hop view | el: ring_fsync_perpetual_crash, ring_async_perpetual_crash, ring_async_perpetual_crash_phi2, ring_oblivious_async_stop |
| `assemble` (GR) | `gridModel` (GR:1586) | el: grid_fsync_perpetual, grid_async_perpetual_chirality, grid_async_perpetual_chirality_phi2, grid_async_perpetual_phi2, grid_async_perpetual_phi3, grid_fsync_stop_chirality_phi2, grid_async_stop, grid_async_stop_chirality, grid_async_stop_chirality_phi2, grid_async_stop_phi2 |
| `assemble` (GR) | `triModel` (GR:1970) | el: triangular_fsync_perpetual, triangular_fsync_perpetual_chirality_phi2 |
| `assemble` (GR) | `obliviousRingModel` (GR:2218) | oe: ring, ring_ssync, ring_randomized_ssync, ring_exclusive_perpetual |
| `ObliviousGridFull.assemble` | `gridModel` with φ = a + b | oe: grid |
| `LuminousRing.assemble` / `.assembleObliviousStop` | paper model `Papers/Ooshita2022Ring.lean` | ring_fsync_perpetual, ring_fsync_stop / ring_oblivious_fsync_stop |
| `LuminousRingAsync.assemble` / `.assembleStop` | `Papers/Ooshita2022RingAsync(Stop).lean` | ring_async_perpetual / ring_async_stop |
| `LuminousRingPhi2.assemblePerpetual` / `.assembleStop` | `Papers/Nagahama2023Ring.lean` | ring_async_perpetual_phi2 / ring_async_stop_phi2 |
| `LuminousGrid.assemble` | own (`viewG`, `runG`) | grid_fsync_stop |
| `LuminousGridVariants.assembleChirality` / `.assemblePhi2` | own | grid_fsync_stop_chirality / grid_fsync_stop_phi2 |
| `LuminousGridPerpetual.assemblePerpChirality` / `…Phi2` | own | grid_fsync_perpetual_chirality / …_phi2 |
| `LuminousTorusPhi1.assemble` / `.assembleChirality` | own, φ = 1 | torus_fsync_perpetual / …_chirality |
| `LuminousTorus.assemble` / `.assembleChirality` | own, φ = 2 | torus_fsync_perpetual_phi2 / …_chirality_phi2 |
| `RingDeploymentTeam.assembleT` | `circleSystemRel` | ring-deployment oriented |
| `ObliviousGraphGathering.assembleT` | ring engine | ring_rr, ring_rr_distinct, ring_sequential, ring_ssync_blind |
| `assembleCompleteT` / `assembleHypercubeT` | own | complete_rr, complete_fsync_strong / hypercube_rr |

**The variant-specific engines (`Luminous*`, `RingDeploymentTeam`'s circle) do not read the axes
record at all.** For them, "class" below means whether the engine *implements* what the record
says. The record is used only in `assumptions` (bookkeeping).

Classes: (a) own semantics; (b) read as another value; (c) ignored; (d) only restricts the
admitted instances.

---

##### GraphRobotAxes

###### scheduler

| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.fsync` (17) | GR graphModel/gridModel/triModel | (a) | GR:326-331, `holdsRun … \| .fsync => IsFSync e.sched` | `IsFSync σ := ∀ t, σ t = Set.univ` (`Common/Schedule.lean:35`) | |
| `.fsync` | LuminousRing, LuminousGrid*, LuminousTorus* | (a) | `SolvesFSYNC := ∀ e, e.IsFSYNC → P e` (Ooshita2022Ring:273); `runG`/`runC`/`runR2`/`run2G`/`runT` step every robot | the engines are synchronous by construction | |
| `.ssync` (2) | GR obliviousRingModel | (a) | GR:326-331 `.ssync => IsSSync e.sched` | non-empty and fair rounds, atomic LCM | ring_ssync, ring_randomized_ssync |
| `.async` (15 of 19) | GR (graphModel, gridModel, obliviousRingModel), ObliviousGridFull, RingDeploymentTeam | **(b) read as fair atomic rounds (fair SSYNC, possibly empty rounds)** | GR:326-331: `\| .async => e.sched.Fair ∧ (NoFaults e → Async.IsFairTrace alg e.conf)`; RDT `circleTeamTask` uses `Scheduler.holds` (GR:307-314: `ExecUnder (fun σ => σ.Fair) e ∧ AsyncRun e`) | The run `e` is a round run (`RelaxedExecution`: atomic rounds). `AsyncRun`/`IsFairTrace` only *restricts* it, and every fair round run meets it (`AsyncRun.of_fair`, GR:363). No stale snapshot or pending move is ever admitted. GR:316-323 says so: "the library's ASYNC stays a restriction of the papers' (impossibilities transfer, algorithms do not)". | Variants: el ring_async_perpetual_crash, ring_async_perpetual_crash_phi2, ring_oblivious_async_stop, the 8 grid_async_*; oe ring, ring_exclusive_perpetual, grid; ring-deployment oriented. |
| `.async` (4 of 19) | LuminousRingAsync, LuminousRingPhi2 | (a) **real ASYNC** | `AsyncExecution` (Ooshita2022RingAsync:94-118), `AExec` (Nagahama2023Ring:319-337) | per-robot stage (0 → 1 → 2 → 3) and a `plan` computed at the Look and applied at the Move (`asyncPlan`, `asyncConf`). The light changes at the end of Compute, so a move on a stale snapshot is possible. Fairness: every robot Looks infinitely often. Termination (`ExploresTerminatingA`/`ExploresTermA`) also asks that no robot has a pending action. | ring_async_perpetual, ring_async_stop, ring_async_perpetual_phi2, ring_async_stop_phi2. Moves are instantaneous (documented). |

###### visibility

| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.phi1/.phi2/.phi3` | GR graphModel/gridModel | (a), but see S1 | GR:1210 `GraphRobotProgram.Run … (axes.visibility.range)`; `Visibility.range` GR:430; `hopView` Robots:204 `visible := {x \| d.dist (c i).1 ((adv i).invFun x) ≤ φ}` | The colours of nodes beyond φ are `0`. **However** `origin := (adv i).toFun (c i).1` is a *global* node name seen through a graph automorphism (see S1). | phi3 only on grid_async_perpetual_phi3 |
| `.phi1/.phi2` | GR triModel | (a) | `triView` Tri:257 (egocentric, `origin := 0`) | ball of graph distance ≤ φ, names relative to the robot | no position leak |
| `.phi1` | GR obliviousRingModel | **(b) read as full view** | GR:2116-2129 `look := fun adv c i x => multiplicityReading d (ringCount … ((c i).1 + ringSign n (adv i) * x))`: x ranges over all of `ZMod n` | documented GR:2052 ("The visibility field of the axes is **not read**") | matches the papers (full view); the recorded `phi-1` is a generator default that is not in `assumptions` for oe |
| `.phi1` | ObliviousGridFull | (b) read as full view | `fullTask` uses `fullRange a b = a + b`; `assemble_ignores_visibility` (rfl) | documented; matches [Devismes2012Grid] | |
| `.phi1` | LuminousRing, LuminousRingAsync | (a) | `View` = (left, own, right, colour) (Ooshita2022Ring:139) | | |
| `.phi2` | LuminousRingPhi2 | (a), φ = 2 exactly | `View2` (l2, l1, own, r1, r2) (Nagahama2023Ring:81) | The survey says "φ ≥ 2"; the engine fixes φ = 2 (documented). | |
| `.phi1/.phi2` | LuminousGrid/Variants/Perpetual | (a) | `nbhdG` (4 neighbours); `offs` = the 12 offsets with Manhattan distance 1 or 2 (LGV:438) | | |
| `.phi1/.phi2` | LuminousTorusPhi1 / LuminousTorus | (a) | `nb4` / `slot` (12 offsets) | | |
| `.phi1` | RingDeploymentTeam | (c) | the circle view is the whole set of points (RDT:84) | ring-deployment uses `planeVisibility` | harmless (a default) |

###### chirality

| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.none` | GR graphModel (ring) | (a) | GR:1127, only `.common` restricts; otherwise `adv t i` ranges over all `Frame`s. `RingChirality.Allowed .none = Set.univ` (Robots:700) | the frame is chosen per robot per round (`e.adv t i`), so robots are self-inconsistent | ring frames = dihedral group, so no position leak |
| `.none` / `.common` | GR gridModel | (a) **with leak S1** | GR:1537; `GridChirality.Allowed .none = Set.univ`, `.common = gridRotations` (Robots:911) | Frames are **automorphisms of the whole grid**: 4 (or 8 when a = b) for `.none`; `{id, rot180}` for a non-square grid under `.common`. | see S1 |
| `.none` / `.common` | GR triModel | (a) | GR:1917 `axes.chirality = .common → TriFrame.Oriented (e.adv t i)`; `Oriented f := f.mirror = false` (Tri:171) | 12 or 6 local frames, per round | |
| `.none` | GR obliviousRingModel | (a) | GR:2184 (`.common → adv = true`); otherwise `Adv := Fin k → Bool` per round | | |
| `.none` | ObliviousGridFull | (a) | `gridEnv` GR:1537 | full view, so the leak is harmless | |
| `.none` | LuminousRing/Async/Phi2 | (a) | `well : WellDefined rule` (`A v.rev = (A v).map mirrorAct`); the scheduler picks `either` | | |
| `.none` / `.common` | LuminousGrid / LGV.assembleChirality / LGP | (a) | canonical view under the 8 symmetries (`canonG`) or the 4 rotations (`canonR`, `rots`); `AdmissibleG/C/R2`, frame per robot per round | the adversary picks a frame that realises the canonical view (documented as equivalent) | |
| `.none` / `.common` | LuminousTorus / Phi1 | (a) | `allFrames` (8) or `rotFrames` (4) | | |
| `.none` | RingDeploymentTeam | (c), **contradicts `frames`** | `circleSystemRel` has `Adv := Unit` and translation-only views: the ring is **oriented** | The axis record says `chirality := .none` and `frames := .chirality`. The engine follows `frames`. | bookkeeping only (`chirality` is not in the family's assumptions) |

###### memory

| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.both` (30) | GR graph/grid/tri | (a); **light only: confirmed** | GR:1056-1060, 1488-1492, 1669-1672, 1865-1869: `… ∧ alg.states = 1` | the colours of all visible robots are in `HopView.colours` | item 28 is really fixed in all four GR algorithm types (also `CircleAlgorithm`, GR:1284) |
| `.both` | every Luminous* engine | (a), light only | the rule is a function of the view only (`Algo Col := View Col → Option (Col × Move)`, `rule : GView colours → …`, `TView`) | no state type exists | |
| `.none` (8) | GR graph (ring_oblivious_async_stop) | (a) | GR:1057 `axes.memory = .none → alg.colours = 1 ∧ alg.states = 1` | one colour, so the light carries nothing | |
| `.none` | GR obliviousRingModel | (a) by construction; the axis is not read | `Light := Unit`, `toAlgorithm` has state `Unit` (GR:2116, 2156) | | |
| `.none` | ObliviousGridFull | (a) | `GridRobotAlgorithm.Admissible` | | |
| `.none` | LuminousRing.assembleObliviousStop | (a) | `.onPrograms (fun a => a.colours = 1)` | | |
| `.none` | RingDeploymentTeam | (a) | RDT:124 `memory = .none → u.colours = 1 ∧ u.states = 1` | `CircleUniformAlgorithm.Admissible` has **no** `states = 1` conjunct (unlike GR:1284). Harmless for `.none`; latent for `.both`. | |

###### multiplicity

| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.strong` (37) | GR graph/grid/tri | (a) by construction; the axis is **not read** | `hopView_card` (Robots): the view is a multiset of colours per node | `.none`/`.weak` would also be read as strong (`grep axes.multiplicity` hits only GR:2210-2212) | only `.strong` occurs on these sub-engines |
| `.strong` | GR obliviousRingModel | (a) | GR:2059 `multiplicityReading \| .strong => fun c => c` | **The docstring contradicts the record.** GR:2034-2035 says "the variants of the family carry `multiplicity := .weak` (the generator's table `GRAPHROBOT_OVERRIDES`)". The generator (`scripts/generate_models.py:327`) overrides only `exclusivity`, and `GRAPHROBOT_DEFAULTS` gives `strong`; `Survey/ObliviousExploration/Models.lean:58,114,170,227` have `.strong`. | see S4 |
| `.strong` | Luminous* | (a) | `occ` multisets; `countG`/`contentG` counts per colour | | |
| `.none` (1) | RingDeploymentTeam | (a) | RDT:84 `look := … Set.range (fun j => (c j).1 - (c i).1)` (a set) | | |

###### exclusivity

| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.towers` (37) | GR graph/grid/tri, ObliviousGridFull | (a), no constraint | GR:1128, 1538, 1918 (`.exclusive →` only) | | |
| `.towers` | LuminousRing*, LuminousGrid* | (a) | towers allowed (`GConfig`: "several robots may share a node"); LGP documents the deviation from the paper | | |
| `.towers` | **LuminousTorus, LuminousTorusPhi1** | **(b) read as exclusive** | `SolvesTorus` (LT:241-247, LT1:117): exclusive start, no two robots on one node, no swaps | The engine follows [Darwich2023Torus] (exclusive). The axis record (`.towers`, a generator default) is wrong for all 4 torus variants. | the direction is safe for algorithms; lower bounds are only for exclusive algorithms |
| `.exclusive` (1) | GR obliviousRingModel | **(b) read as an adversary restriction, not as a requirement** | GR:2185 in `obliviousRingEnv`: `(axes.exclusivity = .exclusive → ∀ t i j, i ≠ j → (e.conf t i).1.1 ≠ (e.conf t j).1.1)`. `obliviousRingTask` (GR:2209-2213) has `obliviousRingEnv axes e → …` as a hypothesis. | Runs with a collision are excluded **from the quantification**, so an algorithm need not avoid collisions. The goal's `runExclusive e` is then implied by the environment. Swaps along an edge are not stated. | ring_exclusive_perpetual; see S3 |

###### faults and crashes

| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.none`, crashes `0` | GR all | (a) | GR:1130 `axes.faults = .none → NoFaults e` | | |
| `.crash`, crashes `1` (3) | GR graphModel (ring) | (a) | GR:1131 `CrashFaults axes.crashes e`; goal GR:1186 `∀ d : CrashData e, AtMostFaulty axes.crashes d.crashed → PerpetualGoalWithCrashes …` | `CrashData.crashes`: the robot is frozen after `crashAt` (`Common/Faults.lean:146-156`) and **stays in `conf`, so it is visible** in the others' hop view. A crashed robot does not count toward visits. Under `.async`, a faulty run is constrained only by `sched.Fair`. | ring_fsync_perpetual_crash, ring_async_perpetual_crash, ring_async_perpetual_crash_phi2. f = 1 is fixed, not every f (documented, GR:851-861). |
| `.none` | Luminous*, RDT | (a) by construction | no fault mechanism | | |

###### algorithm

| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.deterministic` (37) | all | (a) by construction | the programs are functions | | |
| `.randomized` (1) | GR obliviousRingModel | **(b) read as deterministic** | `axes.algorithm` is read only at GR:940 (`axesToAssumptions`). `ObliviousRingProgram.compute : ∀ n, RingView n → RingStep` (GR:2100) | no coin, no probability space, no "with probability 1" goal | oe ring_randomized_ssync; see S2 |

###### goal

| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.perpetual` | GR graph/grid/tri | (a) | GR:1185-1189 (with crash reading) | `buildModel` matches on `goal.goal` (`GraphRobotGoal`), not `axes.goal`. I checked that the two agree for all 38 variants. | |
| `.terminating` | GR graph/grid/tri (el) | (a) (working tree) | GR:1181-1183 `Survey.ObliviousExploration.TerminatingGoal e.conf` = every node visited and `∃ T, ∀ t ≥ T, c t = c T` | uncommitted change (item 32) | |
| `.terminating` | GR obliviousRingModel, ObliviousGridFull | (a) | GR:2194-2200 | | |
| `.exclusivePerpetual` | GR obliviousRingModel | (a), but see the exclusivity row | `ExclusivePerpetualGoal e.conf (runExclusive e)` | | |
| `.perpetual` / `.terminating` | Luminous* | (a) | `ExploresPerpetually`, `ExploresTerminating` (`NoEnabled` from `t₀`), `ExploresTerminatingA` (also no pending action); grid/torus: eventually constant run, or every node visited infinitely often | | |
| `.terminating` | RDT | (a) | `circleGoal` | | |

###### start

| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.designated` (32) | GR graph/grid/tri | (a) | GR:720-725 `StartPolicy.pick … \| .designated => program`; `admits` GR:1409 is `True` | | |
| `.designated` | Luminous* | (a) | `start : ∀ n, Config …` / `start : ∀ m n, GConfig …` | The start may depend on the size (it is the algorithm's choice). LT/LT1 require it to be exclusive. | |
| `.towerFree` (5) | GR obliviousRingModel | (a) | GR:2171-2177 `StartOk … \| .towerFree => Function.Injective pos`, ∀-quantified in the task (GR:2209) | `admits p w := 0 < p.robots ∧ p.robots < w.n` (GR:2231) is (d) | |
| `.towerFree` | ObliviousGridFull | (a) + (d) | `startConfig` with `pick` (adversary's); `admits := axes.start.ok (w.start …)` (injective) | | |
| `.arbitrary` (1) | RDT | (a) | `w.start` from the instance; `admits … axes.start.ok w.start` = True | the source excludes coincident starts through `.excluding` (generator) | |

###### topology, frames, and the plane and graph fields

| field = value | builder | class | where / evidence | remarks |
|---|---|---|---|---|
| topology `.ring/.grid/.triangular` | GR | (a) | GR:2375-2389 `buildModel` matches on `axes.topology` | `.torus` routes to `torusModel` (GR); no torus variant uses it now |
| topology (all) | Luminous*, ObliviousGridFull, RDT | (a) by builder | | |
| frames `.none` | GR exploration | (c) | read only in `axesToAssumptions` (ring-deployment branch) | bookkeeping for el/oe |
| frames `.chirality` | RDT | (a) | translation-only view, `Adv := Unit` | |
| ids `.anonymous` | all | (a) by construction | one rule for every robot | |
| direction `.undirected`, dynamics `.static` | all | (a) by construction; never branched | | only these values occur |
| body `.point`, opacity `.transparent`, planeVisibility `.unlimited` | RDT | (a) | positions are points; the view is the full set | |
| opacity `.transparent` | **LuminousTorus (φ = 2)** | **(b) read as opaque** | `wcell` LT:139: `if isFar o ∧ occT c (shift p (half o)) then .hidden else …` | torus_fsync_perpetual_phi2 and torus_fsync_perpetual_chirality_phi2: the record says transparent, the engine hides nodes (as in the paper) |
| opacity `.transparent` | LGP φ = 2 | (a) | transparent (paper: opaque; documented) | |
| movement `.nonRigid` | RDT | **(b) read as rigid** | RDT:84 `move := fun _ c i δ => (c i).1 + δ` (always arrives) | documented in RDT ("not repaired") |
| body/opacity/planeVisibility/movement | GR graph/grid/tri/oblRing, Luminous* | (c) | | not meaningful on graphs |

---

##### GatherAxes

| field = value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| scheduler `.sequential` (5) | assembleT, CompleteT, HypercubeT | (a) | OGG:250-254 `Scheduler.allows`: `IsSequential σ` (exactly one robot per round, fair) | the `Execution` structures use `axes.scheduler.allows axes.order active` | |
| scheduler `.ssync` (1) | assembleT | (a) | `.ssync, _, σ => IsSSync σ` | ring_ssync_blind | |
| scheduler `.fsync` (1) | CompleteT | (a) | `.fsync, _, σ => IsFSync σ` | complete_fsync_strong | |
| order `.roundRobin` (4) | all three | (a) | OGG:246 `RoundRobin σ := ∃ π : Equiv.Perm (Fin k), ∀ t j, t % k = j.val → σ t = {π j}` (one fixed cyclic order) | ring_rr, ring_rr_distinct, hypercube_rr, complete_rr | |
| order `.arbitrary` (3) | all three | (a) with sequential; (c) with ssync/fsync | `\| .fsync, _, σ`, `\| .ssync, _, σ` ignore the order | correct: the order is meaningful only for sequential | |
| multiplicity `.none` (6) / `.strong` (1) | all three | (a) | OGG:211 `cap \| .none, c => min c 1 \| .strong, c => c`; used in `view` (OGG:223), `cview` (OGC:63), `hview` (OGH:62) | | |
| initial `.arbitrary` / `.dispersed` | all three | (a) + (d) | OGG:257 `Initial.ok \| .dispersed, s => Function.Injective s`, inside `ringSolves` and `admits` (OGG:273-279); OGC `cOk`, OGH `hOk` | | |
| network `.ring/.complete/.hypercube` | builder routing | (a) by builder; **never branched** | `assembleT` always runs the ring engine, whatever `axes.network` is | correct for the 4 ring variants | |
| faults `.none`, direction `.undirected`, dynamics `.static` | all | (a) by construction | single-valued inductives; read only in `axesToAssumptions` | | |

The frames are chosen per activation in all three engines: an orientation `±1` on the ring; a
permutation fixing the robot's node on K_n (`frame_fix`); `z ↦ p ⊕ π z` on Q_d. These are
exactly the automorphisms that send the frame's origin to the robot's node. No defect found in
the GatherAxes engines.

---

##### Suspicious findings, by severity

**S1 (high, latent). In GR `gridModel`, the hop view leaks the robot's global position, and every
GR program is told the size of the instance.**
- `hopView` gives `origin := (adv i).toFun (c i).1` (Robots:213), and the frames are
  automorphisms of the whole grid (`Frame` requires a global adjacency-preserving bijection;
  `GridChirality.Allowed .none = Set.univ`).
- A grid has only 4 (8 if square) automorphisms, and only `{id, rot180}` under `.common` on a
  non-square grid. So a φ = 1 robot learns its coordinates up to that symmetry group. It also
  learns `a, b`: `compute : ∀ (a b : ℕ), …` (GR:1466).
- The robots of [Nagahama2022Grid], [Bramas2023Chirality] and [Rauch2021Chirality] are myopic
  and do not know the size. Under `.common`, the robot here also tells the row axis from the
  column axis.
- Ring and torus frames include all rotations or translations, so they leak no position. But
  `compute` still receives `n`, or `a b` (ring GR:1024; tri GR:1843, whose docstring at GR:1830 says
  "uniform in the two sides", which is false; the grid docstring at GR:1455 says the same).
- Effect: algorithms (upper bounds) are weaker claims than the papers'; lower bounds are
  stronger.
- Variants: the 10 GR grid variants listed above (all rows stated); the 4 GR ring variants (they
  know `n`); the 2 triangular variants (they know `a b`). The proved triangular upper bound uses
  `compute _ _` (TriangularLights:693, TriangularTriangle:558), so the witness is uniform, but
  the model does not require it.
- `LuminousRing.lean`'s header already lists "tells it the size n … writes its view in a frame
  of the ring graph" for the ring. I found no note of the grid position leak.

**S2 (high, for the one variant). `algorithm = .randomized` is read as deterministic.**
- `axes.algorithm` occurs only in `axesToAssumptions` (GR:940).
- `ObliviousRingProgram.compute` is a function, and the goal has no probability.
- A deterministic impossibility in this model would "refute" the randomized claims
  ([Devismes2013Probabilistic], [Devismes2010Small]).
- Variant: oe ring_randomized_ssync. Its rows are all stated or vacuous now.

**S3 (high, for upper bounds). `exclusivity = .exclusive` is an assumption on the adversary.**
- `obliviousRingEnv` (GR:2185) drops every run with two robots on a node, so an algorithm that
  collides under some schedules is not required to avoid it. The goal's `runExclusive` is then
  trivially true.
- Lower bounds transfer: a failing collision-free run is a failure in the paper too. Upper bounds
  do not.
- Edge swaps are not stated (GR:1150 notes this).
- The same pattern is in `graphEnv`, `gridEnv`, `torusEnv` and `triEnv`, where only `.towers`
  occurs now.
- Variant: oe ring_exclusive_perpetual. Its upper-bound rows are "restricted" in `axes.json`, and
  `lb_*` are proved.

**S4 (medium). Several engines implement stronger values than the record, or a different one.**
- **ASYNC is read as fair atomic rounds** for 15 of 19 async variants (all except the 4 paper
  ring engines). This is documented (GR:316-323, ObliviousGridFull header), but any proved upper
  bound in those models is an SSYNC result.
- **Multiplicity**: oblivious-exploration ring variants get `.strong` (exact counts). The papers
  and the engine's own docstring (GR:2034-2035) say `.weak`, and the claimed
  `GRAPHROBOT_OVERRIDES` entry does not exist. Upper bounds are weaker than the papers'. Variants:
  oe ring, ring_ssync, ring_randomized_ssync, ring_exclusive_perpetual.
- **Torus engines read `exclusivity .towers` as exclusive**, and the φ = 2 torus reads `opacity
  .transparent` as opaque. The engine matches [Darwich2023Torus], but the axes record is false for
  all 4 torus variants (exclusivity) and for 2 (opacity).
- **Ring deployment**: `movement .nonRigid` is read as rigid (documented). `chirality .none` is
  recorded while the engine is oriented; it follows `frames = .chirality`.

**S5 (low).**
- **Visibility is ignored, read as full view**, in obliviousRingModel and ObliviousGridFull. This
  matches the papers and is documented.
- **φ ≥ 2 is fixed to φ = 2** in LuminousRingPhi2 (documented).
- **Crash budget**: `crashes = 1` stands for "every f" (documented).
- **`CircleUniformAlgorithm.Admissible` lacks `states = 1`**, while the other admissibility
  definitions have it. It is unreachable with `memory = .none`.
- **Stale row statuses**: `axes.json` still lists ring_oblivious_async_stop rows as proved, but
  `Survey/ExplorationLuminous/Proofs.lean:60-62` now say "stated only" (item 32).

**Confirmed fixed: internal state beyond the lights.**
- Every GR algorithm type (ring, grid, torus, triangular, circle) has `alg.states = 1` in
  `Admissible`.
- Every Luminous* engine has no state type at all; the rule reads only the view and its light.
- The oblivious ring has `Unit`.
- The only gap is the latent RDT one above.

### Appendix C — PlaneAxes

#### Engine audit: `PlaneAxes` (plane assembler)

Scope: `Assemble/Plane.lean` (`assemble`, `assembleT`), `Assemble/PlaneArbitraryLights.lean`
(`PlaneArbitraryLights.assembleT`), `Assemble/PlaneEventModel.lean`, `Assemble/PlaneAsync.lean`,
with `Plane/LCM.lean`, `Plane/Robots.lean`, `Common/Round.lean`, `Common/Faults.lean`,
`Common/Schedule.lean`. Read-only; nothing built.

Only five families have `PlaneAxes` models (`Gathering`, `MutualVisibility`, `PatternFormation`,
`Scattering`, `UniformCircleFormation`; `grep -l "PlaneAxes where" Survey/*/Models.lean`). The
other families in the brief (convergence, circle-formation, k-grouping, near-gathering, flocking,
leader-election-plane, separation, partitioning-plane, pattern-sequences,
universal-pattern-formation) have no `PlaneAxes` model.

Builders: **T** = `Plane.assembleT` (63 variants). **AL** = `PlaneArbitraryLights.assembleT`
(4 variants: gathering `two-lights`, `two-fcom-ssync`, `lights-ssync-selfstab`, `fcom-sequential`).
AL reuses T's system, admission, `PlaneScheduler.holdsRun`, `PlaneFrames.holdsRun`,
`PlaneFaults.holdsRun`, `PlaneEventAdmitted` and goals. The only difference is that the instance
carries the initial colours (`PlaneArbitraryLights.lean` `initialConf`, `lightOfNat`). So unless a
row says otherwise, each class below holds for both builders.

Classes: (a) implemented with its own semantics; (b) read as another value; (c) ignored
(bookkeeping only); (d) only restricts the admitted instances.

**How the dispatch works.** `assemble` (Plane.lean:3221) branches on `axes.EventAsync`
(Plane.lean:3004, `scheduler = .async ∧ atomicAsync = false`). If it holds, `goal`, `Solves`,
`time` and `timeBounded` all use the event runs (`PlaneEventMeets`, `PlaneEventSolves`,
`planeEventTime`, `PlaneEventTimeBound`: Plane.lean:3226, 3234, and the `time`/`timeBounded`
fields). Otherwise they use the round runs. AL does the same at its `goal`, `Solves`, `time` and
`timeBounded`.

---

##### scheduler

| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.async` (31) | T, AL | **(a)** event runs | Plane.lean:3004, 3226, 3234; PlaneEventModel.lean:80-111 | `.look i` stores `.looked adv s.seen` (l.88). `.compute i` runs `alg.compute (s.conf i).2 (sys.look a cf i)` on the **stored** `cf` (l.93) and sets `.moving (sys.move a cf i …)`. `.progress i q` moves the robot to `q` if `paths.on (s.conf i).1.1 y q` (l.101). `.arrive i` puts it at the target. | Look, Compute and Move are separate events. The snapshot can be stale: other robots act between `look` and `compute`. Robots are seen in the middle of a move (`progress`). Fairness applies to correct, non-halted robots (`PlaneEventAdmitted`, Plane.lean:2884-2889). Every robot starts idle. No generated `Models.lean` sets `atomicAsync` (`grep atomicAsync Survey` finds nothing; `.atomic` occurs only in theorems named `…_ssync`/"superseded"). **No ASYNC row of a generated model can be discharged by round runs.** |
| `.ssync` (24) | T, AL | (a) | Plane.lean:1952 → Schedule.lean `IsSSync` | `(∀ t, (σ t).Nonempty) ∧ σ.Fair` | Atomic rounds (`Common.step`). |
| `.fsync` (7) | T | (a) | Plane.lean:1951 → `IsFSync` | `∀ t, σ t = Set.univ` | |
| `.sequential` (1) | T, AL | (a) | Plane.lean:1953 → `IsSequential` | `(∀ t, ∃ a, σ t = {a}) ∧ σ.Fair` | Only `fcom-sequential`. |
| `.async` with `atomicAsync := true` | T | (b) read as fair atomic rounds | Plane.lean:1954 | `\| .async => PlaneAsync.holdsRun e` | Reachable only through `PlaneAxes.atomic`. No generated variant uses it. |

##### memory

| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.oblivious` (31) | T | (a) | Plane.lean:816-820, LCM.lean:716 | `planeLight .none c = Unit` | No light. `colours = 0`. |
| `.fsta` (5) | T | (a) | LCM.lean look `.own`; sightLook `.own` | `ownLight := some (cfg i).2`, `othersLights := observe d 0` | Own light only. |
| `.fcom` (5) | T, AL | (a) | LCM.lean look `.others` | `ownLight := none`, others' lights | Others' lights only. |
| `.lights` (22) | T, AL | (a) | `.both` | own and others' lights | |
| (all) | T, AL | lights are the **only** memory | Plane.lean:1762 | `compute := fun _ snap => alg.compute (planeSnapshot.view …)` | `planeState` (`ℕ → Bool` for non-oblivious memory, Plane.lean:1384-1387) is written but never read. The program also never reads the frame (`planeSnapshot.view` drops it). No internal state leaks. |

##### algorithm (randomness)

| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.deterministic` (54) | T | (a), vacuous | Plane.lean:891 | `\| .deterministic => StateBlind sys alg` | Holds by `rfl` for every program (Plane.lean:4428-4432: "the engine's compute ignores the state"). |
| `.randomized` (9) | T | **(b) read as deterministic** | Plane.lean:892, 1762, 1384-1387 | `\| .randomized => True`; `compute := fun _ snap => …` | There is no probability space and no coin. The "random tape" `ℕ → Bool` is the program's own `init`, never read. Runs are quantified ∀ (Solves) or ∃ (goal). Already recorded for scattering and pattern formation (`Survey/Scattering/Proofs.lean` header; pattern-formation tracker rows 13-16 and 26). |

##### frames (and `unit`)

| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.none` (38) | T, AL | (a) | Plane.lean:1963-1967 (rounds), 2807-2819 (events); Plane.lean:831-835 | `FramesAllowed … (PlaneFrames.group fr) .selfInconsistent k …` | Group O(2)×scale. Reflections allowed. The adversary chooses the frame per robot per round, or per *Look* in event runs (`.looked adv`). The origin is also free (`Frame.origin`). |
| `.chirality` (7) | T | (a) | `Common.Plane.chirality` | `F.R.det = 1` (LCM.lean `mem_chiralityFrames_similarity`) | |
| `.oneAxis` (9) | T | (a) | `Common.Plane.oneAxis` | `F.R 0 1 = 0 ∧ F.R 1 1 = 1` | North is fixed; the x-axis may flip. |
| `.compass` (9) | T | (a) | `Common.Plane.compass` | `F.R = 1` | Scale and origin are still free. |
| consistency | all | fixed to **self-inconsistent** | Plane.lean:1966 | `.selfInconsistent` | No value gives consistent frames. Whether each source assumes variable disorientation was not audited (see S4). |
| `unit .variable` (default, 58) | T, AL | (a) | Plane.lean:447-459 | `\| .variable, _ => True` | The scale may change at every Look. |
| `unit .fixed` (3: two-fcom-rigid, two-fsta-rigid, two-fsta-async) | T | (a) | Plane.lean:449 | `∃ s, ∀ t i, sc t i = s i` | Read in both run kinds (1965, 2818). |
| `unit .known` (2: two-fcom, two-fsta) | T | (a) | Plane.lean:450 | `∀ t i, sc t i = 1` | The program measures in the global unit, so it knows δ = 1. |

##### movement

| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.rigid` (22) | T, AL | (a) | LCM.lean:659 | `\| .rigid => (adv.frames i).toGlobal a` | |
| `.nonRigid 1` (41) | T, AL | (a) | LCM.lean:660, 510-514 | `stopPoint (cfg i).1 … (adv.travel i) δ` | δ is a **global** length. A move shorter than δ is completed (`else D`). On instances whose moves are shorter than 1, non-rigid behaves as rigid. This is standard because instances are arbitrary and the scale is unknown (except under `unit known`, where the sources assume δ known). In event runs the stop point is fixed at Compute from the Look-time `travel` (EventModel l.93-96), and `progress` moves monotonically along the segment. |

##### visibility

| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.unlimited` (55) | T, AL | (a) | LCM.lean:343 | `SeesUnlimited … := True` | |
| `.limited 1` (8) | T | (a), with a caveat | Robots.lean:202; LCM.lean:343 | `SeesLimited V c i j := dist (c i) (c j) ≤ V` | Radius 1 in the **global** unit, measured centre to centre. The program is not told V in its own unit unless `unit = known`, and all 8 limited variants keep `unit = variable` (S2). For fat robots the radius is not a normalisation (S1). |

##### opacity

| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.transparent` (42) | T, AL | (a) | Plane.lean:1704-1706 | `\| .transparent => (planeLightSystem …).look` | |
| `.opaque` (21) | T | **(a)** | Plane.lean:1704, 1707-1708, 1527-1530, 1535-1538; Robots.lean:212 | `sightRobots … := (visibleRobots vis c i).filter (sight c i)`; `SeesOpaque c i j := ∀ l, l ≠ i → l ≠ j → c l ∉ openSegment ℝ (c i) (c j)` | The view really hides robots behind others: positions, colours and multiplicity are all built from robots in sight. A fat body uses `SeesFat` (a unit disc meeting the open segment blocks it). The event runs use the same `sys.look`. |

##### multiplicity

| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.none` (56) | T, AL | (a) | LCM.lean look, `Multiplicity.observe .none` | the view is a Finset of positions | Own position included (LCM.lean `visiblePositions`), so no free detection. |
| `.weak` (5) | T | (a) | Multiplicity.lean:65 | `Occupancy.ofCount n := if n = 1 then .single else .multiple` | Global weak detection, including the robot's own point. |
| `.strong` (2) | T, AL | (a) | `observe .strong` (Finsupp counts) | | |

##### body

| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.point` (57) | T, AL | (a) | Robots.lean:34 | `PointConfig _ := True` | |
| `.fat` (6) | T | **(d)**, plus the opaque sight, plus the goal reading where one exists | Plane.lean:1364 (`PlaneBody.holds axes.body w.2.start`), 1527-1530 (sight); Robots.lean:30 | `FatConfig c := ∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)` | **Movement ignores the body.** `planeMove` lets discs pass through or overlap each other. Overlap is penalised only by goal readings that check `FatConfig`: the MV `.fat` reading and the PF `.fat` reading. In round runs (`fat-fsync` MV, `fat-randomized-fsync` PF) those checks happen only at round ends, so a disc can pass through another during a move. **UCF `fat-ssync` and `fat-async-limited`** use the point goal (`GoalFatAsyncLimited c := Goal c`, UCF Goal.lean:283-290), so there the body only restricts the start, and the sight for the opaque variant (S3). |

##### faults, faultBudget, crashAllButOne

| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.none` (54), budget 0 | T, AL | (a) | Faults.lean `NoFaults`; Plane.lean:2888 | `AtMostFaulty 0 d.crashed` in event runs forces `crashed = ∅` | |
| `.crash` (6), budget 1 | T | (a) | rounds: `CrashFaults` (Faults.lean:162); events: `PlaneEventCrash.frozen` | "a crashed robot has no event from its crash time on" | A crashed robot stays visible and frozen. In event runs it may crash in the middle of a move and stay there. ASYNC crash variants: gathering `crash-one-axis-opaque`, MV `crash-one-axis`. |
| `.byzantine` (3), budget 1 | T | (a) in round runs | Faults.lean:102 | `∃ F, AtMostFaulty f F ∧ ∀ t i, i ∉ F → e.FollowsStep t i` | Position, light and state are arbitrary every round. All three variants are SSYNC or FSYNC. |
| `.byzantine` in event runs | T | (b) read as crash | Plane.lean:2757-2758 | "the Byzantine value is read as the crash one here" | **Does not occur**: no ASYNC Byzantine variant. Latent. |
| `crashAllButOne true` (2) | T | (a) | Plane.lean:1031 | `\| .crash => if axes.crashAllButOne then k - 1 else axes.faultBudget` | Used in both run kinds (`runBudget`). |

##### ids

| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.anonymous` (62) | T, AL | (a) by construction | — | One `PlaneProgram` for all robots | |
| `.homonymous 1` (1, gathering `homonymous`) | T | **(c) ignored** | used only at Plane.lean:1296 (`axisValues`) | `("ids", axes.ids.id)`; `PlaneIds.holds` (901) is never called by the engine | With ℓ = 1, ignoring the value coincides with anonymous. Known: tracker rows 9-11, `HomonymousScope.engine_ignores_ids`. |

##### program extensions

| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `keepLight true` (1, two-fcom-rigid, ASYNC) | T | (a) in event runs | Plane.lean:2772 | `if axes.keepLight && alg.keep (…) then old else new` | Round runs ignore it (doc of `PlaneAlgo.keep`). No SSYNC/FSYNC variant sets it. |
| `terminate true` (1, two-fcom, ASYNC) | T | (a) in event runs | Plane.lean:2860, 2884-2889 | `HaltsAt := axes.terminate = true ∧ r.ev t = .compute i ∧ …`; "∀ i t, r.HaltsAt t i → ∀ t' > t, (r.ev t').robot ≠ some i" | Fairness is waived for halted robots. A halted robot stays visible with its new light. |

##### other fields

| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `connectedGatheringStart true` (4) | T | (d) | Plane.lean:1367-1370 | `if axes.connectedGatheringStart then … (visibilityGraph V w.2.start).Connected` | Gathering only, as intended. |
| `recorded` (7) | T | (c), as documented | Plane.lean:1305 | `filter fun p => p.2 ≠ axisDefault p.1 ∨ p.1 ∈ axes.recorded` | Changes the assumptions, not the model, as its doc states. |
| `atomicAsync false` (default, all) | T, AL | (a) | Plane.lean:3004 | | |

---

##### Suspicious findings, ranked

**S1 (high, new).** In UCF `fat-async-limited`, fat bodies with `visibility = limited 1` make the
model degenerate. Fat robots start with centres at least 2 apart (`FatConfig`, Robots.lean:30;
`PlaneBody.holds .fat`), and visibility is centre to centre with radius 1 (`SeesLimited`,
Robots.lean:202). **At time 0 no robot sees any other robot.** The robots are oblivious with a
compass, and scale and origin are free, so every robot sees only itself, and the adversary
chooses where that self appears. Its rows (UCF tracker rows 21-22, [Mondal2020Uniform]) cannot
be discharged by a real algorithm. The tracker's R6 calls the radius a "placeholder" but does not
record that it blinds the robots. Fix: a radius larger than 2 (relative to the unit disc), or a
radius parameter. Variant: `uniform-circle-formation/fat-async-limited`.

**S2 (medium, new).** Under limited visibility the robots are never told V. V is a global length,
and every `limited 1` variant has `unit = variable`, so a program cannot know V in its own units.
GtC and Ando-style algorithms use V: [Degener2011Tight] says robots "observe other robots that are
within unit distance"; [Castenow2022Unifying] frames are only "rotated and inverted"; Ando 1999
has V known. Their claim rows are then probably unprovable as generated, as happened with
Masuzawa VD for rendezvous. Variants: gathering `limited-fsync` (rows 28-30), `limited-compass`,
`limited-compass-rigid`, `limited-one-axis`; pattern-formation `limited`; scattering `limited`,
`async-rigid-blind`; UCF `fat-async-limited`. [Flocchini2005Limited] states no agreement on unit
distance, so its compass rows may be fine; check per source. Fix: route `unit known` (or a
known-V flag) per source in `PLANE_UNIT_ROUTING`.

**S3 (medium, partly new).** The fat body has no movement semantics. Discs may pass through and
overlap each other. Overlap is penalised only where the goal checks `FatConfig`, and in round runs
(MV `fat-fsync`, PF `fat-randomized-fsync`) only at round ends, so a disc can pass through another
during a move. In **UCF `fat-ssync` and `fat-async-limited` the goal is the point polygon goal**
(`GoalFatAsyncLimited c := Goal c`), so there "fat" only restricts the start (and the sight).
These models are weaker than the sources, which require collision avoidance, so an upper bound
proved there would not transfer. These rows are still STATED ONLY, so nothing booked is affected
yet.

**S4 (medium, already known).** `algorithm = randomized` is read as deterministic for every
memory value. The program never reads the state (Plane.lean:1762), and `.randomized => True` /
`.deterministic => StateBlind` are both trivially true. There is no probability space. The
deterministic Dieudonné lower bound (scattering row 3) is booked with the qualifier "DETERMINISTIC
ONLY", which is correct. Pattern-formation tracker row 26 says the bits are "an adversarial tape".
That is inaccurate: the tape is the program's own `init`, and it is never read. Variants:
pattern-formation `randomized`, `randomized-chirality`, `fat-randomized-fsync`; scattering (all 6).

**S5 (low, already known).** `ids` is ignored (`homonymous 1` coincides with anonymous). Variant:
gathering `homonymous`.

**S6 (low, latent).** In event runs Byzantine is read as crash (Plane.lean:2758). No ASYNC
Byzantine variant exists today. A future ASYNC Byzantine variant would silently become a crash
variant.

**S7 (low, remark).** Frames are always self-inconsistent: rotation within the group, origin, and
(under `unit variable`) scale change at every Look. No value gives consistent frames. This is
deliberate for rendezvous (`PLANE_UNIT_ROUTING`), but it was not checked against each source.

**S8 (low, remark).** AL randomises the initial colours, but in event runs every robot still
starts idle (no pending Look or Move). That is a narrower self-stabilisation than an arbitrary
initial phase; it matters only for the ASYNC `two-lights` variant.

**Verified as clean:**
- **ASYNC.** Generated ASYNC variants run on real event runs: separate L, C and M; stale
  snapshots; robots seen while moving; non-rigid stops; crashes in the middle of a move; Keep and
  terminate. The old round reading is reachable only through `.atomic`, used only in `…_ssync`
  theorems. The ASYNC tracker rows that are PROVED cite proofs over `model_<v>`, whose type is the
  event semantics.
- **Opacity** really hides robots, for points and for fat discs.
- **Lights** are the only memory.
- **FSTA and FCOM** give the right view: own light only, and others' lights only.
- **Multiplicity** (all three levels) and **crashAllButOne** are implemented.
- **Non-rigid δ = 1** is a global length, which is meaningful because instances are arbitrary and
  scale-free.

### Appendix D — SearchAxes and MTAxes

#### Engine audit: `SearchAxes` (Assemble/Search.lean) and `MTAxes` (Assemble/MovingTarget.lean)

Read-only audit, 12 Nov 2026. Line numbers: `S:` is `MobilityMatters/Assemble/Search.lean`, `M:` is
`MobilityMatters/Assemble/MovingTarget.lean`, `D:` is `MobilityMatters/Search/Domains.lean`, `DX:` is
`MobilityMatters/Search/DomainsExtra.lean`. The per-variant values come from
`search/assumption-audit/axes.json`.

Classes: **(a)** implemented with its own semantics; **(b)** read as another value; **(c)** ignored
(no branch outside bookkeeping); **(d)** only restricts the admitted instances or algorithms.

Builders: `assemble` (S:1721; 53 variants: 43 evacuation, 7 linear-search, 3 chauffeuring) and
`assemblePatrol` (S:1812; 4 patrolling variants). The two builders differ
only in the start clause (`Admissible` S:1415 requires `γ w r i 0 = w.start`; `PatrolAdmissible`
S:1774 requires `γ w r i 0 ∈ w.fence`). So the tables give one class for both unless a row says
otherwise.

Where the semantics live: `WellFormed` (S:1392) restricts instances; `Admissible`/`PatrolAdmissible`
restrict algorithms (start, `SpeedOk`, staying in the domain, `CommOkF`, `FaultsOk`, determinism,
`speed = 1`); `Task`/`TaskWithin` (S:1522, S:1577) plus `withMovement` (S:1620), `taskDeadline`
(S:1649) and `taskMeasure` (S:1665) give the goal and the measure. `axesToAssumptions` (S:662) is
bookkeeping.

---

##### SearchAxes.communication

| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.f2f` (26) | both | (a) | `Learns` S:865 → `FaceToFace` D:45; used in `CommOk` S:939 and `NewsReaches` S:1096 | `FaceToFace γ i j s t := i = j ∨ ∃ u, s ≤ u ∧ u ≤ t ∧ γ i u = γ j u`, so robots must be at the same point at the same time | **News is not relayed.** `NewsReaches` needs a direct channel from the finder `j` to `i` (`Learns c … (alg.γ w r) j i u s ∧ Found alg w j u`), so a chain finder → m → i does not count. See finding 5. Absence reports are not modelled either (known, `proof/search-commok-repair.md` §7.1). With **Byzantine** faults the channel is asked in the run of `w` only (S:1103), which in effect removes communication between robots (finding 2). |
| `.sr` (2: `disk_two_sr`, `line_sr`) | assemble | (a) | `SenderReceiver` D:51 | `FaceToFace γ i j s t ∨ (i ∈ S ∧ j ∉ S ∧ s ≤ t)`: senders reach non-senders instantly, at any distance; every other pair needs a meeting | `S = alg.senders` is chosen by the **strategy** and its size is not constrained. With two identical robots, the strategy's best choice (one sender) is the source's model [Georgiou2022Asymmetric]. |
| `.wireless` (29) | assemble | (a) | `Wireless` D:56 | `Wireless _γ _i _j s t := s ≤ t`: instant, global, from every robot to every robot | The crash and Byzantine filters on what counts as news still apply (`NewsFor`). |

##### SearchAxes.faults

| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.none` (43) | both | (a) | `ShapeFor .none = SameShape` S:1056; `NewsReaches .none` S:1100; `FaultsOk .none` S:1282 | Any robot's discovery is news. Budget 0, so `w.faulty = ∅` (`WellFormed` S:1394). | |
| `.crash` (6) | assemble | (a) | `SameShapeUpToFaults` S:1047 (robots do not know who is faulty); `message .crash = none` S:1071; `NewsReaches .crash` S:1101 (only a discovery by a non-faulty robot is news, in the same run); tasks exclude faulty robots (`i.val ∉ w.faulty`, e.g. S:1438, S:1469) | The adversary picks `w.faulty` in the instance, after the algorithm (claims are `∀ w` for a fixed algorithm), and the strategy cannot read it before any news. A crashed robot keeps moving along the algorithm's trajectory and is silent: the "fails to detect or report" reading of [Czyzowicz2017Faulty]. | |
| `.crash` (1: `graph_faulty`) | assemblePatrol | **(c) in the task** | `TaskWithin .patrolling = Idle (alg.γ w alg.coins) w.fence alg.T` S:1604 | `Idle` counts the visits of **every** robot, faulty ones included. The source [Czyzowicz2017Patrolmen] says "faulty robots, whose visits do not count". | Already known: G-P3(3) in `verify/survey/patrolling.md`. |
| `.byzantine` (8, all with budget 1) | assemble | (a), with a defect | `message .byzantine = w.lies` S:1070; `NewsFor .byzantine` (a difference of messages) S:1088; `NewsReaches .byzantine` S:1103 | A faulty robot's message is the adversary's `lies j u`, which may be silent or false. A Byzantine robot **moves as the algorithm says**: only its messages are adversarial. Its own discovery is not news even to itself (its message is the lie). | **Channel only in the run of `w`** (left unchanged on purpose, search-commok-repair §4.4). With f2f this blocks every informed divergence (finding 2). The 3 chauffeuring variants are Byzantine only because Byzantine is the family's default; the survey records no faults for them (finding 1). |
| `.byzantine` with budget 0 | – | – | – | **Does not occur**: all 8 Byzantine variants have `faultsBudget = 1`. If it did occur, `w.faulty = ∅`, but `CommOkF` would still use the run-`w`-only channel, so f2f and sr would be stricter than `.none`. | |

Also: `FaultsOk` (S:1280) constrains only `alg.reports`, and **no other definition reads
`reports`** (grep: S:1282–1286 only). So it is always satisfiable: take honest reports. It is
effectively bookkeeping (c). The real fault semantics are in `message`, `NewsFor` and
`NewsReaches`, and in the `∉ w.faulty` clauses of the tasks.

##### SearchAxes.faultsBudget

| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `0` (43) | both | (a)/(d) | `WellFormed`: `w.faulty.card ≤ axes.faultsBudget` S:1394 | No faulty robot. | |
| `1` (14) | both | (a)/(d) | same | At most one faulty robot, chosen by the adversary. | The survey's `f` is general, but every generated faulty variant fixes `f = 1`. The robots count `.any` also admits `k = 1, f = 1`: the only robot is faulty, so `EvacuationAll` is vacuous there and `LinearSearch` is impossible. |

##### SearchAxes.speeds

| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.equal` (43) | both | (a) | `SpeedOk .equal = EqualSpeeds (alg.γ w alg.coins)` S:1164; `EqualSpeeds = ∀ i, SpeedBounded 1` D:32; and `alg.speed i = 1` (`Admissible`, last clause) | Speed ≤ 1, read on the outcome `alg.coins`. For deterministic strategies the trajectory does not depend on the outcome, so this is enough. | |
| `.distinct`, disk + `all` (`disk_two_speeds`) | assemble | (a) | `SpeedOk .distinct` S:1165 reads `w.speeds` (the instance's, in `SameShape`, so known to all); `distinctSpeedRange (.disk,.all)`: `v0 = 1, 1 ≤ v1`, the others 1 (S:1182) | The adversary picks `v ≥ 1` and the robots know it. | The measure does not depend on `v`: `taskDeadline` falls through to `alg.T` (S:1662). Only the line reads `speedBound`. A bound written in `v` needs a domain `D` in `RClaimAt` that fixes `v`. |
| `.distinct`, disk + `queen`/`fetch` (4: `disk_priority_one`, `disk_priority_two`, `fetch_two_wireless`, `fetch_two_f2f`) | assemble | **(b) read as `equal`** | `\| .disk, _ => ∀ i, v i = 1` S:1183 | Every speed is 1. | Intended: the survey records no speeds for these variants, and `distinct` is only the family default. |
| `.distinct`, line (3: `line_two_speeds_f2f`, `line_two_speeds_wireless`, linear `two_speeds`) | assemble | (a) | S:1184 `v0 = 1 ∧ v1 ≤ 1`; deadline `speedBound w.speeds · dist / min(v0,v1)` S:1655–1658 | As in [Bampas2019Speeds]. | |
| `.distinct`, chauffeuring (3) | assemble | (a), but harmful | `\| _, _ => True` S:1185 | Any positive speeds, chosen by the adversary, while the deadline is a constant `alg.T`. | So no finite `T` works (finding 1). The source has a carrying speed `v' < v` instead; `carrySpeed` is never read. |
| `.distinct`, fences (3: `segment`, `circle`, `circle_two_way`) | assemblePatrol | (a) | S:1185 `True`; `fenceBound w.len w.k w.speeds` S:1661 | Any positive speeds, known; the idle bound is a function of them. | |

##### SearchAxes.randomness

| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.deterministic` (55) | both | (a) | `Admissible` clause `axes.randomness = .deterministic → ∀ w r r' i t, γ w r i t = γ w r' i t` | The outcome is irrelevant, so the `alg.coins` readings are faithful. | |
| `.randomized` (2: `line_randomized`, `rays_randomized`; both k = 1, equal speeds, goal search) | assemble | (a); **the fix is in place** | `Task`/`TaskWithin` branch on randomness for linear-search only (S:1534–1539, S:1588–1593) → `LinearSearchRandom` S:1493 and `LinearSearchRandomWithin` S:1557 | Each has (i) `∀ p ∈ alg.dist.support, ∀ i, SpeedBounded (alg.speed i) (alg.γ w p.1 i)` and (ii) `RandomCausal` S:1484 (every support outcome diverges only after a robot **of that outcome** reaches the hidden point); the bound is `alg.dist.expect t ≤ alg.T · dist`, an expectation. So both the speed bound and causality now hold for **every outcome in the support**, not only for `alg.coins`. | Caveats (latent, no current variant hit, except the last): (1) the per-outcome speed bound reads `alg.speed i`, which only the `equal` axis pins to 1; with `distinct` + randomized it would be the strategy's own number. (2) `RandomCausal` has **no channel**: any robot may react at once to a discovery anywhere, which is wrong for k ≥ 2 under f2f/sr. (3) Only the linear-search family branches on randomness; the evacuation, patrolling and chauffeuring tasks read `alg.coins` only. (4) `Admissible` itself (`SpeedOk`, `CommOkF` via `Found` at `alg.coins`) is still read on one outcome; this is harmless because (i) and (ii) sit in `Solves`. (5) `SearchDistribution` is **finitely supported** (a `List`), while Kao's optimal strategies use a continuous random start. The ≤ 4.5912 bound on the line is attainable by discretisation; the exact `RClaimAt … ⨅ γ>1 …` bound of `rays_randomized` is probably **not** attainable with finite supports (not proved here). |

##### SearchAxes.domain

| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.any` (3, chauffeuring) | assemble | (a) as defined, **(b) relative to the survey** | `DomainOk .any` S:1300: `AnyDomainExit` (D:174: convex, bounded, start in the interior, exit on the frontier) | Any bounded convex domain, of any size. | The survey's chauffeuring takes place in the **unit disk**; `any` is only the family default. With an absolute deadline this makes every upper bound false (finding 1). |
| `.disk` (23) | both | (a) | S:1302 `DiskExit`, `unitDisk`, start 0 | | |
| `.triangle` (4) | assemble | (a) | S:1303 unit equilateral triangle, start at the centroid | | |
| `.square` (2) | assemble | (a) | S:1305 unit square, start at the centroid | | |
| `.line` (15) | assemble | (a) | S:1307 the x-axis, `\|x\| ≥ 1`, start 0 | | |
| `.rays` (3) | assemble | (a) | S:1309 `rayPoint`, `starPlane`, `2 ≤ rays`; `ray` and `radius` are not in `SameShape` (fixed 12 Nov) | The metric is Euclidean, but a Lipschitz path that stays in the star must pass through the junction, so the speed bound is faithful. | Evacuation `rays_junction`: `taskDeadline (.evacuation,.all,.rays,_)` falls through to the absolute `alg.T` (S:1662) although the radius is unbounded, so no finite `T` solves the generated model. Acknowledged in the code ("the rays are left to their own bridge"; `EvacuationRaysBridge.lean`). For linear-search the deadline is `raysBound w.rays` (S:1660), which is correct. |
| `.segment` (1) | assemblePatrol | (a) | S:1312 `segmentPlane w.len`, fence = domain | | |
| `.circle` (2) | assemblePatrol | (a) | S:1313 `circlePlane w.len` (circumference `ℓ`) | | |
| `.graph` (1) | assemblePatrol | **(b) read as "any point set"** | `\| .graph => w.fence = w.domain ∧ w.start ∈ w.domain` S:1314 | There is no graph structure, no edge lengths, no connectedness. | Already known: G-P3(1) in `verify/survey/patrolling.md`. |
| `.triangleBoundary` (2) | assemble | (a)/(d) | S:1315 `TriangleBoundaryExit … ∧ w.domain = unitTriangle`; deadline `startBound w.start` S:1659 | The unit **equilateral** triangle; the start is on the boundary and chosen by the adversary (it is in the shape, so known). | `triangle_two_wireless` in the survey: "a non-obtuse triangle … if they may choose their start". The model fixes the equilateral triangle and gives the start to the adversary, with a bound as a function of the start. |
| `.squareBoundary` (1) | assemble | (a) | S:1317 `SquareBoundaryExit`, unit square | | |

##### SearchAxes.exits

| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.one` (53) | both | (a) | `ExitsOk .one = OneExit` (`card = 1`) S:1360, and `w.hidden ∈ w.exits` in `DomainOk` | Exactly one exit, which is the hidden point. | For patrolling it is irrelevant (c). For `fetch` it makes the treasure the exit (see goal). |
| `.two` (3: `two_exits_f2f`, `two_exits_wireless`, chauffeuring `two`) | assemble | (a), with a defect | S:1361: `TwoExits`, every exit `ExitOn d`, pairwise distance `w.sep` (known) | Both exits lie on the boundary, at the known distance. | **Only the designated exit is news**: `Found` (S:893) is `γ … = w.hidden`, and `SameShape` keeps only `w.exits.card`, so a robot that reaches the *other* exit cannot inform anyone, and nobody can react to it (finding 3). |
| `.any` (1: chauffeuring `any`) | assemble | (a) | S:1359 `SomeExits` (`1 ≤ card`) | `ExitOn` is not required for `.any`, so the extra exits may lie anywhere, even outside the domain. | In the worst case this is the one-exit problem, which matches "for any `e`". |

##### SearchAxes.goal

| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.all`, evacuation (31 of the 38) | assemble | (a) | `EvacuationAll` S:1438; `TaskWithin` S:1580 | Every non-faulty robot is at an exit at some `t ≤ deadline`. | |
| `.all`, patrolling (4) and chauffeuring (3) | both | (c) | `Task .patrolling`, `Task .chauffeuring` (S:1541–1542) do not read `kind` | | Harmless: it is only the family default. |
| `.queen` (5) | assemble | (a) | `EvacuationQueen` S:1444; `TaskWithin` S:1583; line deadline `T·dist` S:1653 | The queen index `w.queen` is in the shape, so known. | |
| `.fetch` (2) | assemble | **(b) collapses to `search`** | `EvacuationFetch` S:1450 and `TaskWithin` S:1585, with `ExitsOk .one` and `hidden ∈ exits` | One exit that contains the hidden point means `exits = {hidden}`: the treasure *is* the exit, and `t₂ = t₁` works. | The survey has an exit at a known arc distance α from the treasure. Already known ("DEGENERATE: the treasure is the exit", `verify/survey/evacuation-disk.md` rows 41 and 43). |
| `.weighted` (3) | assemble | (a) | `EvacuationWeighted` S:1458; `TaskWithin` S:1589 `weightedTime w.weight t₁ t₂ ≤ T·dist`; `WeightOk` S:1371 | Robots 0 and 1 reach an exit and stay there. | |
| `.search` (8) | assemble | (a) | evacuation family: `LinearSearch` S:1469, absolute deadline; linear-search: `T·dist` (S:1595), or rays via `raysBound`, or randomized | A non-faulty robot reaches the hidden point. | |
| `.evacuation` (1: linear `two_speeds`) | assemble | (a) | `LinearEvacuation` S:1474; `TaskWithin` S:1598 with `speedBound / min v` S:1657 | Every non-faulty robot reaches the target. | Combinations that are never used (evacuation family + `.evacuation`, linear-search + `.all`, `.queen` and so on) give `False` (S:1531, S:1539, S:1593, S:1603). No current variant hits them (checked against the JSON). |

##### SearchAxes.movement

| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.oneWay` on `circle` (1: `circle`) | assemblePatrol | (a) | `withMovement` S:1623 → `OneWayMovement w.len` (DX:80), for every outcome | The angle never decreases. | |
| `.oneWay` elsewhere (53 assemble + 0 patrol) | both | (c) by design | `\| _, _ => P` S:1627 | The axis constrains only the closed fence. | |
| `.twoWay` (3: `segment`, `circle_two_way`, `graph_faulty`) | assemblePatrol | (a) | S:1625 → `TwoWayMovement w.domain` (DX:86): the robot stays in the domain | This duplicates the domain clause of `PatrolAdmissible`, so in effect "no direction constraint", which is the correct semantics. | |

##### SearchAxes.robots

| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.any` (25), `.one` (4), `.two` (23), `.three` (5) | both | (a)/(d) | `RobotsOk` S:1335 in `WellFormed` and `Admissible`; `admits := w.k = alg.k` | `1 ≤ k`, `k = 1`, `k = 2`, `k = 3`. | |

##### SearchAxes.written

| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| all values | both | (c), bookkeeping by design | `assumptionOfW` S:656 in `axesToAssumptions` S:662 only | | |

---

##### MTAxes (builder `assemble`, M:325; 28 variants)

| field | value | class | where | evidence | remarks |
|---|---|---|---|---|---|
| communication | `.f2f` (19) | (a) for 2 robots; (c) for the 8 one-robot variants | `CommOk` M:279 uses `Search.Learns` | Co-location at the same time; the channel is in the same run as the meeting with the target (`Met`, M:270ff). | Relays are not modelled; the docstring says so, and it does not matter for k ≤ 2. |
| communication | `.sr` (9) | (a) | same | Senders chosen by the strategy, as in Search. | |
| direction | `.away` (17), `.toward` (11) | (a) | `DirectionOk` M:219 fixes `w.toward`; `targetDist` M:232 (`d ± u t`); `optTime` M:241 (`d/(1−u)` or `d/(1+u)`); `WellFormed` M:227 (`u < 1` when away) | When the target moves toward the origin on the line, it crosses the origin and goes on. | Toward: `u` is unbounded, and `Captured` (M:306) needs **all** robots on the target at the **same** time. For `u > 1` a robot cannot follow the target after meeting it, so two robots must be co-located when it passes. That is one reading of "captured when every robot stands on it". |
| knowledge | `.none`, `.speed`, `.distance`, `.full` (8/8/8/4) | (a) | `SameKnown` M:255 with `knowsDistance`/`knowsSpeed` M:245–249, as the antecedent of `CommOk` | `k` and `m` are always known; `d` is known for distance/full; `u` for speed/full; the ray never. | `MTStrategy.T : MTInstance → ℝ` (M:267) is unconstrained, but it is only the claimed ratio and `CapturesWithin` (M:310) checks it, so there is no leak of knowledge. |
| domain | `.line` (22) | (a) | `DomainOk` M:214: `m = 2`, `ray < 2` | | |
| domain | `.rays` (6, all away) | (a) | `2 ≤ m`, `ray < m`; positions in `starPlane` (`Admissible` M:298) | `m` is known. | The toward/rays defect named in the docstring does not occur. |
| faults | `.none` (28) | (a), trivially | single constructor; the model has no faults | | |
| randomness | `.deterministic` (28) | (a), trivially | `MTStrategy` has no outcome argument | | |
| robots | `.one` (8), `.two` (20) | (a)/(d) | `RobotsOk`, `admits` | | |
| speeds | `.equal` (28) | (a) | `EqualSpeeds (alg.γ w)` in `Admissible` M:298 | Speed ≤ 1. | |

No suspicious finding for MTAxes beyond the simultaneous-capture remark.

---

##### Suspicious findings, by severity

1. **HIGH, new: the generated chauffeuring model is unfaithful on five counts** (`chauffeuring/any`,
   `one`, `two`; the rows are STATED ONLY, and `verify/survey/chauffeuring.md` does not record these
   defects):
   - (i) **Domain:** `domain := .any` (the family default) is any bounded convex domain of any size,
     while the survey says the unit disk.
   - (ii) **Speeds:** `speeds := .distinct` with `distinctSpeedRange _ _ = True` (S:1185) lets the
     adversary pick any positive speeds.
   - (iii) **Measure:** `TaskWithin .chauffeuring` uses an absolute `t ≤ alg.T` (S:1605,
     `taskDeadline` falls through at S:1662), while the family's measure is the competitive ratio.
     `goal.measure` is never read by `assemble`. Together (i)–(iii) make `RClaim … atMost 5` (and
     6.6, and 4 + 2π) **false in the model for shape reasons**.
   - (iv) **The crashed robot's position is known:** `w.crashed` is part of `SameShape` and
     `SameShapeUpToFaults` (S:919, S:1051), while the survey says it is an unknown point.
   - (v) **Carrying is not modelled, and a fault is invented:** `carrySpeed` is never read (grep:
     only declarations and `SameShape`), so carrying is not slowed. And `faults := .byzantine,
     faultsBudget := 1` comes from the family default; the survey records no faults. The adversary
     may make the active robot Byzantine, and then its own discovery is not news even to itself
     (`message` S:1068–1070).
2. **HIGH, partly known: f2f + Byzantine removes communication between robots**
   (`disk_byzantine_f2f`; `chauffeuring/any`, `one`, `two`).
   - **The mechanism:** `NewsReaches .byzantine` asks for the channel in the run of `w` only
     (S:1103), and `Admissible` asks `CommOkF` for both orders.
   - **The example:** finder A reaches the exit `p` of `w` and meets B in `w`. B's divergence
     between `w` and `w'` then needs a meeting with a robot whose message differs, **in `w'`**. But
     in `w'` robot A follows the default plan: it is pinned by the pairs `(w', w'')` in which `p`
     is not an exit. So B can diverge only on its own discovery.
   - **What is known:** search-commok-repair §4.4 says this case was "left unchanged", but not that
     f2f Byzantine collapses to "no communication". No Byzantine lower bound has been proved yet.
     Any upper bound that relies on meetings (for example 3 + 4π/k + 2 sin(π/k) for
     `disk_byzantine_f2f`) cannot be admitted.
3. **HIGH, new: with two exits, only the designated exit is news** (`two_exits_f2f`,
   `two_exits_wireless`, `chauffeuring/two`, and the extra exits of `chauffeuring/any`).
   - **The mechanism:** `Found` (S:893) is `γ … = w.hidden`, and `SameShape` compares only
     `exits.card`. Take `w = (hidden e1, exits {e1, e2})` and `w'' = (hidden e1, exits {e1, e3})`,
     both well formed with the same `sep`. Then no robot may diverge after a robot reaches `e2`
     until someone reaches `e1`. So the finder of the non-designated exit escapes, but it cannot
     tell anyone, even wirelessly.
   - **What it breaks:** source algorithms that announce the first exit found cannot be admitted.
   - **What it does not break:** the proved lower bounds (rows 67–68 of
     `verify/survey/evacuation-tracker.md`) keep both exits unseen, so they stay sound.
   - **The danger:** a future lower bound that uses more than the found clause could be unsound.
4. **MEDIUM-HIGH, known: `graph_faulty`.** The `.graph` domain is read as any point set (S:1314).
   The crash faults are ignored by the patrolling task (S:1604 counts the visits of faulty robots).
   This is G-P3 in `verify/survey/patrolling.md`, still open.
5. **MEDIUM, new as stated for Search: f2f/sr news is never relayed.** `NewsReaches` needs a direct
   `Learns` from the finder to the receiver. Affected f2f variants with three or more robots:
   `disk_three_f2f`, `disk_many_f2f`, `triangle_many_f2f`, `line_f2f`, `disk_crash_f2f`,
   `disk_byzantine_f2f`, and chauffeuring ×3. Algorithms that relay news cannot be admitted, and
   a lower bound that uses more than the found clause could exceed the truth. The MovingTarget
   docstring states this limitation; Search.lean does not. Absence reports are a separate, known
   restriction (search-commok-repair §7.1).
6. **MEDIUM, known: `fetch` collapses to `search`** (`fetch_two_wireless`, `fetch_two_f2f`). One exit
   that contains the hidden point makes `exits = {hidden}`. It is already flagged DEGENERATE.
7. **MEDIUM, acknowledged: evacuation `rays_junction`.** In the generated model the deadline is an
   absolute `alg.T` (S:1662) while the radius is unbounded, so no strategy solves every instance.
   The real proofs go through `EvacuationRaysBridge.lean`.
8. **MEDIUM, latent: the randomized fix.** It is confirmed: per-outcome speeds and `RandomCausal`
   in `Solves` and `goal` (S:1484–1505, S:1557).
   - **Remaining caveats:** the speed bound reads `alg.speed` (it is safe only because `equal` pins
     it to 1); `RandomCausal` has no communication channel (it is wrong for k ≥ 2); only
     linear-search branches on randomness; distributions have finite support. The last caveat
     probably makes the exact `rays_randomized` `RClaimAt` bound unattainable; this is unverified.
9. **LOW:**
   - **Disk speeds:** for `.disk` with a goal other than `all`, `distinct` is read as all speeds 1
     (intended, since the survey records no speeds). For `disk_two_speeds`, the measure is not a
     function of `v` (use `D` to fix `v`).
   - **Faults:** `FaultsOk` is vacuous because `reports` is never read. Byzantine robots move as
     the algorithm says (only their messages are adversarial): check this against
     [Czyzowicz2021Byzantine] before proving any Byzantine *upper* bound.
   - **Triangle:** `triangleBoundary` fixes the equilateral triangle, while the survey has a
     non-obtuse triangle and a start the robots choose.
   - **Budget:** `faultsBudget = 1` in every faulty variant, while the survey's `f` is general.
   - **MT:** capture must be simultaneous.

### Appendix E — the seven small engines (BlackHole, Broadcast, CollisionFree, Deciding, EnergyDelivery, UniformDeployment, Matter)

#### Axis-semantics audit of seven small engines (read-only, 12 Nov 2026)

What each class means: **(a)** the value has its own semantics; **(b)** the value is read as another value; **(c)** the value is ignored (no branch outside bookkeeping); **(d)** the value only restricts which instances are admitted (or which instances are well formed).
`axesToAssumptions` and `recorded` are treated as bookkeeping. Paths are relative to `MobilityMatters/`. Line numbers are those of the current working tree.

---------------------------------------------------------------------------------------------------

##### 1. `BlackHoleAxes`, `Assemble/BlackHole.lean` `assemble` (9 variants)

Engine: `Papers/BlackHoleModel.lean` (async), `Papers/BlackHoleSyncModel.lean` (sync), `Papers/BlackHoleEmerging.lean` (eventual).

###### appearance
| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.initial` (7) | assemble | a | `SolvesAt` 439-447, `CostBound` 486-494 | `.initial => ∀ b, b ≠ home … → SolvesWith …` | The black hole is fixed from the start, universally quantified. |
| `.eventual` (2: emerging_sync, emerging_ring_sync) | assemble | a | `SolvesAt` 441-443 → `EventualSolves .sync` 432 → `BlackHoleEmerging.ESolves` | `∀ u t₀, (u = h → 1 ≤ t₀) → ∃ T, SSolved … (erun … u t₀ h P T)`. `eround` kills an acting agent whose node is the hole after the round. | Both variants are sync. The async branch (433-434) silently falls back to the initial reading, but no variant uses it (the generator refuses it). |

###### direction / dynamics / faults
| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.undirected` (9) | assemble | a (hard-wired) | `PortGraph` / `net G` with `rev` ports | Single-constructor type | — |
| `.static` (9) | assemble | a (hard-wired) | — | Single constructor; the graph is fixed in `World` | — |
| `.none` (9) | assemble | a (hard-wired) | — | No fault mechanism exists | — |

###### knowledge
| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.none` (4) | assemble | a | `AlgoOf` 317, `protoOf` 324 | `KnownAlgo.P : ℕ → (D : ℕ) → ProtoT tm D`, run with `(size t w) (Ports t w)` | The agents know `n` (the survey's level 0). They are also given the port bound `D`, which is harmless because `D` is the adversary's and `n` bounds the degree. |
| `.sod` (2: async_sod, emerging_ring_sync) | assemble | a + d | `protoOf` 325, `Admitted` 498-500 | `P (size t w) (Ports t w) (codeOf t w)`; an instance is admitted only if `WeakSoD … ∧ OrientedOf …` | On rings, `OrientedOf` requires every `lab x = 0`, which gives a consistent orientation. |
| `.map` (3) | assemble | a | `protoOf` 326 | `MapAlgo.P : (w : World t) → …` | The protocol sees the whole instance (graph, labelling, home). The hole `b` is quantified outside, so the map does not reveal it. |

###### marking
| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.whiteboards` (4) | assemble | a | `marked` 379 | `.whiteboards, … => P`; boards are ℕ, written atomically in `actStep` | `board0` is the protocol's choice but the same on every node, so it carries no information. |
| `.tokens` (2) | assemble | a | `marked` 380 → `tokenize` 360-375 | The board is a token count starting at 0; the agent's carried count is held in its state; `tokenCount` clamps drops and pick-ups, so tokens are conserved. | — |
| `.none` (3) | assemble | a | `marked` 381 → `unmark` 336-345 | `fun s v => ((Q.act s v).1, v.board, …)` writes back what was read | In sync the agents still see co-located agents (`SView.mates`), as in the sync papers. |

###### timing
| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.async` (6) | assemble | a | `ProtoT` 281, `SolvesWith` 421-422, `BlackHoleModel.run`/`Fair` | `Solves … := 0 < k ∧ ∀ σ, Fair σ → ∃ T, Solved …`. Each event `(i,true)` makes agent `i` act or arrive; agents in transit are delivered by their own event; agents do not see each other. | This is a real asynchronous adversary over arbitrary fair interleavings. Caveat (documented, not an axis defect): for `.async, .none, .arbitrary` (async_whiteboards, tokens) the goal is the covering walk (`coverGoal` 412-415), not the location of the hole. |
| `.sync` (3) | assemble | a | `ProtoT` 282, `SolvesWith` 423 | `srun` is synchronous; `SView.mates` lists the co-located agents | — |

###### topology
| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.arbitrary` (7) | assemble | a + d | `World` 213, `GraphInst` 174-189 | `noLoops`, `twoConnected` | Simple 2-connected graphs. |
| `.ring` (2) | assemble | a | `World` 214, `graph` 247 (`ringL n hn lab`) | Every port labelling is allowed | — |

---------------------------------------------------------------------------------------------------

##### 2. `BroadcastAxes`, `Assemble/BroadcastAgents.lean` `assembleT` (7 variants)

###### communication / direction / ids / initial / timing
| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `communication .local_` (7) | assembleT | a | `BState.next` 261-267 | `informed i ∨ ∃ j, informed j ∧ pos' j = pos' i` | The message passes only between co-located agents at the end of a round; agents crossing on an edge do not meet. Visibility is global, as in the paper. |
| `direction .undirected` (7) | assembleT | a (hard-wired) | `SimpleGraph` | — | — |
| `ids .unique` (7) | assembleT | a | `BAlgorithm.step … → Fin agents → Fin n` | The centralised step addresses each agent by its index | — |
| `initial .dispersed` (7) | assembleT | d | `InstanceOk` 229-230 | `Function.Injective w.start` | — |
| `timing .sync` (7) | assembleT | a (hard-wired) | `run` 283-287 | — | — |

###### dynamics
| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.static` (1) | assembleT | a | `AdvOk` 274-276 | `ax.dynamics = .static → adv s = G` | — |
| `.oneInterval` (6) | assembleT | a | `AdvOk` 274-276, `run` 287 | `adv s ≤ G ∧ (adv s).Connected`; `adv : BState → SimpleGraph` is evaluated every round on the whole state (positions, statuses, history) | The graph really changes. The adversary is adaptive and chooses a connected spanning subgraph each round, before the move. Agents move only along edges of the snapshot (`moveTo`). |

###### topology
| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.arbitrary` (2) | assembleT | d | `Topology.holds` 211 | `True` | — |
| `.ring` (1) | assembleT | d | 212 | `IsRing` | — |
| `.complete` (1) | assembleT | d | 213 | `G = ⊤` | — |
| `.bipartite` (1) | assembleT | d | 214 | Has a proper 2-colouring | This is any bipartite graph, which matches the survey's note (Observation 3.3). |
| `.hypercube` (1) | assembleT | d | 215 | `IsHypercube` | — |
| `.grid` (1) | assembleT | d | 216 | `IsGrid`, `a, b ≥ 1` | — |

Remark: `BAlgorithm.step n G …` (line 245) gives the algorithm the **footprint** `G`. The paper says (Das2026Broadcast, §2) "they do not know the dynamic network G in advance". The model gives the agents a little more than the paper does, but this only matters for upper bounds.

---------------------------------------------------------------------------------------------------

##### 3. `CFAxes`, `Assemble/CollisionFree.lean` `assemble` (10 variants)

| field = value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| coverage `.each` (7) | assemble | a | `Covers` 433-435 | `∀ i v, ∃ t, pos … t i = v` | — |
| coverage `.team` (3) | assemble | a | `Covers` 436 | `∀ v, ∃ t i, pos … t i = v` | — |
| direction `.undirected` / dynamics `.static` / timing `.sync` (10 each) | assemble | a (hard-wired) | `run` 418-420 | Single constructors | — |
| help `.none` (8) | assemble | a | `Admissible` 364-365 | `axes.help = .none → alg.colours = 0` with `oracle ≤ colours`, so every pebble is 0 | — |
| help `.pebbles` (2) | assemble | a | `CFAlgo.oracle : (w : CFInstance) → …`, `viewCore.pebble` 317 | The oracle sees the whole instance, wake-up rounds included | This matches Das2025Collisionfree: "The Oracle knows the graph, the starting positions of the agents, and their wake-up schedule". |
| knowledge `.none` (3) | assemble | a | `know` 368-376 | `bound := none`, `map := none` | — |
| knowledge `.boundN` (5) | assemble | a + d | `know` 370, `WellFormed` 274 | `some w.bound` with `n ≤ bound` | The file documents that the agents get a bound rather than `n` itself, which is slightly stronger for upper bounds. |
| knowledge `.map` (2) | assemble | a | `know` 372-375 | Full ports plus the agent's own start | — |
| nodeIds `.labelled` (4) | assemble | a | `labelOf` 303-306, `nbrLabels` 314-316, `AllStop` 442 | Labels `v+1`; the agent must also return to its start | — |
| nodeIds `.anonymous` (6) | assemble | a | same | Labels are 0 | — |
| start `.simultaneous` (5) | assemble | d | `WellFormed` 275 | `∀ i, w.wake i = 0` | — |
| start `.delay` (5) | assemble | a | `step` 413, `CFInstance.wake` | `if t < w.wake i ∨ stopped then s i else …` | `wake` is part of the adversary's instance; a sleeping agent is visible and counts for collisions (`NoCollision` quantifies over every `t`). |
| team `.any` (4) | assemble | d | `TeamOk` 262 | `2 ≤ k ≤ n`; `Know` does not contain `k` | — |
| team `.two` (6) | assemble | d | `TeamOk` 263 | `k = 2 ∧ 3 ≤ n` | — |
| topology `.arbitrary`/`.tree`/`.bipartite` (7/2/1) | assemble | d | `TopologyOk` 266-269 | `.tree`: `∑ deg + 2 = 2n` (together with connectedness this is a tree); `.bipartite`: a 2-colouring | — |
| vision `.none` (4) | assemble | a | `viewCore` 318-333 | `presence = false`; `ball`, `same`, `link` are `none`/`false` | — |
| vision `.presence` (3) | assemble | a | 318-319 | `decide (∃ p : Fin (deg v), occ (nbr v p))`: whether some neighbour is occupied, without saying which | — |
| vision `.radius1` (1), `.radius2` (2) | assemble | a | `CFVision.radius` 297-300; `ball`/`same`/`link` 321-333 | The induced ball of that radius with occupancy | `viewCore_congr` 571 proves the view depends only on the nodes seen. |

There are no suspicious CF findings.

---------------------------------------------------------------------------------------------------

##### 4. `DecideAxes`, `Assemble/DecidingAgents.lean` `assemble` (5 variants)

| field = value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| certificate `.none` (5) | assemble | a (by absence) | `Program.init : Know → ℕ → List Bool → ℕ` | No certificate input | — |
| communication `.local_` (5) | assemble | a | `viewOf` 235-238 | `others` is the multiset of states of the co-located agents | States are ℕ, so co-located agents exchange everything they know. |
| direction / dynamics / timing (5 each) | assemble | a (hard-wired) | `stepAll`, `run` | — | — |
| ids `.unique` (5) | assemble | a + d | `run` 260 (`init know (ids i) …`), `InstanceOk` 271 | `Function.Injective w.ids`; ids are the adversary's | — |
| knowledge `.none` (3) | assemble | a | `knowOf` 206-207 | `size = none`, `map = none` | — |
| knowledge `.size` (1) | assemble | a | 206 | `some c.g.n` | — |
| knowledge `.map` (1) | assemble | a | 207 | `some c.g` | The agent's own position is not given, so this is the graph up to isomorphism. |
| nodeMemory `.none` (5) | assemble | a (by absence) | — | There are no whiteboards | — |
| team `.unknown` (1) | assemble | d | `Team.ok` 265 | `1 ≤ k`; `team := none` | — |
| team `.known` (1) | assemble | a + d | `knowOf` 208, `Team.ok` 267 | `team := some c.k`; `2 ≤ k` | — |
| team `.single` (3) | assemble | d | `Team.ok` 266 | `k = 1` | — |

There are no suspicious findings.

---------------------------------------------------------------------------------------------------

##### 5. `EDAxes`, `Assemble/EnergyDelivery.lean` `assemble` (5 variants)

| field = value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| budgets `.individual` (2) | assemble | d (no restriction) | `InstanceOk` 147-149 | — | — |
| budgets `.uniform` (3) | assemble | d | 149 | `ax.budgets = .uniform → ∀ i j, budget i = budget j` | — |
| direction / dynamics (5 each) | assemble | a (hard-wired) | — | — | — |
| graph `.arbitrary` (2) | assemble | d | `GraphClass.holds` 142 | `True` | — |
| graph `.planar` (1) | assemble | d | 143, `IsPlanar` 135-138 | A straight-line drawing without crossings | I checked that a node lying inside a non-incident edge is excluded, through any edge at that node (the graph is connected). |
| graph `.path` (2) | assemble | d | 144, `IsPath` 129-130 | — | — |

There are no axis findings. Running time is deliberately not modelled (`timeBounded := False`).

---------------------------------------------------------------------------------------------------

##### 6. `UDAxes`, `Assemble/UniformDeployment.lean` `assemble`/`assembleK` and `Assemble/UniformDeploymentAsync.lean` `assemble`

| field = value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| direction `.directed` (1: static_ring) | assemble (atomic) | a | `moveResult` 209 | `.ccw => if dir = .directed ∨ … then p` | A counter-clockwise move is blocked, and the agent sees `blocked`. |
| direction `.directed` | UDAsync.assemble (static_ring_fifo) | a (hard-wired) | doc lines 11, 52-54 | Only `.toward (p+1)` exists | The axes are read only for `goal`. |
| direction `.undirected` (2) | assemble/assembleK | a | `moveResult` 208-209 | — | — |
| dynamics `.static` (1) | assemble / UDAsync | a | `AdvOk` 255-256 | `ax.dynamics = .static → ∀ t c, adv t c = none` | — |
| dynamics `.oneInterval` (2) | assemble/assembleK | a | `UAdversary` 233-234, `run` 244-245, `moveResult` | At most one missing edge per step, chosen by `adv t c` from the whole configuration | The algorithm is deterministic and known, so this matches Shibata2022 (the adversary picks the edge after the agents choose their moves). |
| faults `.none` / initial `.dispersed` / topology `.ring` | all | a / d / a | `InstanceOk` 170-171 | `Function.Injective w.start` | — |
| goal `.exact` (2) | all | a | `Deployed` 271 | Injective, and the image is a `UniformSet` | — |
| goal `.almost` (1, three models) | assemble/assembleK | a | `Deployed` 272-273 | `∃ i₀ U, UniformSet n k U ∧ …` | — |
| timing `.sync` (2) | assemble/assembleK | a | `SchedOk` 250 | `∀ t i, sch t i = true` | — |
| timing `.async` (1) | **assemble (atomic), `model_static_ring`** | **b: read as SSYNC with instantaneous moves** | `SchedOk` 251, `Conf.next` 218-227 | `∀ i t, ∃ t' ≥ t, sch t' i = true`, and in `Conf.next` every activated agent reads the **same** old configuration `c` and moves at once (`pos := fun i => if live i then moveResult … (c.pos i) (out i).2 …`) | There are no agents in transit, no FIFO links, and no stale views beyond one shared snapshot; the view also counts agents exactly (strong multiplicity). This is a semi-synchronous fair scheduler, not the ASYNC of Shibata2018. |
| timing `.async` | UDAsync.assemble, `model_static_ring_fifo` | a | `Fair` 178, `ASolves` 220-221, file doc 1-55 | FIFO queues; one atomic action at a time; messages | This is the source's model. |

---------------------------------------------------------------------------------------------------

##### 7. `MatterAxes`, `Assemble/Matter.lean` + `Assemble/MatterTeam.lean` `assembleT` (31 variants)

`assembleT` (MatterTeam 181-185) dispatches as follows: centralised-transformations → `centralisedModelT`; leader-election → `amoebaModelT`; the other families → `restrictedAmoebaModelT` (adds `familyInput`). A program has a fixed `k` (states) and `q` across teams (`UniformMatterProgram`, MatterTeam 26-27).

###### scheduler
| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.sequential` (9) | assembleT (amoeba) | a | `Scheduler.holdsRun` 402-406 → `Scheduler.schedule` 331-334 | `.sequential => IsSequential σ` (one particle per round, fair; `Common/Schedule.lean` 41) | — |
| `.strong` (9) | assembleT (amoeba) | **b: read as `.sequential`** | 333 | `\| .strong => IsSequential σ` and `\| .sequential => IsSequential σ` are identical | This is defensible (an atomic, serialisable strong scheduler is equivalent to a sequential one), but the two values have the same semantics. |
| `.weak` (13) | assembleT (amoeba) | **b: read as fair SSYNC rounds** | `Scheduler.holdsRun` 404 → `MatterAsync.holdsRun` 383-387; `holdsRun_of_fair` 611 | `holdsRun e := e.sched.Fair ∧ ∃ ae, ae.Fair ∧ (∀ t, … = e.conf t)`, and `e : Execution` must satisfy `step_eq : conf (t+1) = step … (sched t) (adv t) (conf t)` (`Common/Round.lean` 198). `holdsRun_of_fair` proves that **fairness alone implies holdsRun**. | So weak is exactly "a fair schedule of atomic rounds with arbitrary subsets". The stale snapshots of `Common/Async` cannot be used, because the run must also be a round execution. In a round, `step` (`Round.lean` 132-137) gives every active particle the same old configuration, and `moveFrom` (`Matter/LCM.lean` 225-252) checks occupancy only in that old configuration. Two particles that are active together can therefore expand into the same empty node: physical validity is proved only for strong/sequential (`runAdmissible_physicallyValid` 1352-1355, hypothesis `hs`). |
| (centralised: weak ×2) | centralisedModelT | c (not meaningful) | — | The model of a central controller does not read it | This is a filler value. |

###### activation (field present in 1 definition; the default is `.adversarial`, used by the other 30)
| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.adversarial` (default, 30) | assembleT | a | `Activation.holdsRun` 449 | `.adversarial => Scheduler.holdsRun s e` | This is the scheduler's own condition, unchanged. |
| `.eventDriven` (1: scattering event_driven, weak) | assembleT | a | 450-452 → `EventDrivenAsync` (`Matter/Activation.lean` 82-86) | The run is the round-boundary trace of an async execution in which only awake particles Look, and every awake particle Looks later | The usual fairness of `e.sched` is not required, as intended. |

###### memory
| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.oblivious` (12) | assembleT | a | `MatterProgram.Admissible` 1166-1170 | `k ≤ 1 ∧ ∀ v s m, (p.compute v s m).1 = (p.compute v p.init (fun _ => none)).1` | This is correct as a constraint, but see suspicious finding F3 (leader election). |
| `.constant` (19) | assembleT | **b: read as "constant states, no communication"** | `Admissible` 1171 (`0 < particles` only); `toAlgorithm` 1194-1200 | `let out := p.compute v s (fun _ => none)` passes no neighbour flags, and `out.2.2` (the flags written) is dropped | The `k` states are fixed across teams in `assembleT`, which is good. The local communication of the amoebot model (flags per incident edge) is absent; the file itself says so (lines 186-193). |

###### algorithm
| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.deterministic` (23) | assembleT | a | `MatterProgram.compute` is a function | — | — |
| `.randomized` (8) | assembleT | **c: ignored (read as deterministic)** | Never read. `grep axes.algorithm` gives only `axesToAssumptions` 1049; `Randomness.rule` 731 is defined but unused. | `compute : AmpView → Fin k → … → AmpAction × Fin k × …` is deterministic, and the doc says (198-202) "the Look–Compute–Move engine is deterministic and has no coin to flip … the deterministic rule is the randomised one that ignores the coin"; `MatterTask` 1296: "the two stochastic families are read in their deterministic form" | There is no probability space, no w.h.p. and no expectation. |

###### orientation
| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.none` (20) | assembleT | a, but **time-varying** | `MatterEnv` 1244; `Execution.adv : ℕ → sys.Adv` (`Round.lean` 196) | `(∀ t, Orientation.holds axes.orientation (e.adv t))`; `NoOrientation _ := True` | The adversary re-chooses each particle's rotation and reflection **every round**. In the amoebot model a particle's local orientation is fixed, so a constant-memory particle can store port labels; here it cannot. |
| `.chirality` (8) | assembleT | **b: per-round orientation with no reflection** | 1244, `CommonChirality` (Amoebots 59) | `∀ p, (o p).flip = false` at each `t`, with `rot` free per round | — |
| `.direction` (1: stationary_direction, strong) | assembleT | **b: effectively `.none`** | `CommonDirection` (Amoebots 64-65), `step` (`Round.lean` 134-139) | `∀ p q, (o p).toGlobal 0 = (o q).toGlobal 0` constrains only round `t`, and with `IsSequential` exactly one particle reads `adv` in that round (inactive particles: `step_inactive`) | The common direction can rotate between rounds, and the constraint between particles is vacuous with one active particle, so the adversary has full power over the frame. |
| `.full` (2: oblivious_direction (sequential), silbot_line (weak)) | assembleT | **b: effectively `.none` (sequential); under weak the adversary may play singleton rounds, so it is no stronger than none for correctness** | `FullOrientation` (Amoebots 69-70) | Same argument as `.direction`, and `FullOrientation` does not even force `flip = false` | — |
| (centralised: none ×2) | centralisedModelT | c (filler) | — | — | — |

###### shape
| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.holes` (24) | assembleT | d | `amoebaModel.admits` 1555 → `Shape.holds` 764-767 | `ConnectedShape` | — |
| `.simplyConnected` (7) | assembleT | d | same | `SimplyConnectedShape` | — |
| (centralised ×2, `.holes`) | centralisedModelT | c | — | The instance requires only connected start and target (`CentralisedTransformations/Goal.lean` 400-410) | — |

###### connectivity
| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.connected` (29) | assembleT (amoeba) | a | `MatterGoal.solves` 1374-1375 → `Connectivity.holds` 797-800 | `StaysConnected S := ∀ t, ConnectedShape (S t)`, a postcondition on every admitted run | — |
| `.mayDisconnect` (2: LE deterministic_chirality, SF silbot_line) | assembleT | **b/c: "connected at the start and at a time the program chooses"** | 1375 `Connectivity.holds axes.connectivity p.bound`; `ConnectedAtEnds T S := ConnectedShape (S 0) ∧ ConnectedShape (S T)` | `T = p.bound` is a field of the program (1154, "Legacy endpoint"), and `UniformMatterProgram` keeps it | A program can set `bound := 0`, and then the condition is only initial connectivity, which admission already guarantees. Reconnection is never required. |
| `.connected` (centralised ×2) | centralisedModelT | **c: ignored** | `CentralGoal` 1501-1503 → `RunGoal` (`CentralisedTransformations/Goal.lean` 358-361) | `RotationMove` needs only a pivot neighbour, and there is no connectivity of the intermediate shapes | This is a family axis at its level-0 value, so it may matter for Michail2019's connectivity-preserving rows. Check them. |

###### movement
| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.stationary` (9 LE) | assembleT | a | `solves` 1377 → `Movement.holds` 899-902 → `Stationary occ := ∀ t p, occ t p = occ 0 p` (`Problems/Other.lean` 165) | A postcondition: the program must never move | — |
| `.moving` (22) | assembleT | a | `Moving _ := True` (Other.lean 169) | "May move", so no constraint is correct | For the other families it is a filler value and harmless. |
| `.stationary` (centralised ×2) | centralisedModelT | c (filler) | — | — | — |

###### mechanism
| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.rotation` (centralised `rotation`) | centralisedModelT | a | `CentralGoal` 1503, `CentralTimeBound` 1510 → `Mechanism.move` 831-834 → `RotationMove` (Other.lean 220) | — | — |
| `.sliding` (centralised `sliding`) | centralisedModelT | a | same → `RotationOrSlidingMove` (Other.lean 232) | — | — |
| `.rotation` (29 amoebot variants) | amoeba | c (filler, not a family axis) | — | — | Harmless. |

###### space
| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `.twoD` (1: hybrid planar) | assembleT (restricted amoeba) | **b: the hybrid model is read as an amoebot particle system** | `familyInput` MatterTeam 171 (`axes.space = .twoD`), `MatterTask .hybridShapeFormation` 1309-1310 | `Specs.FormsShape (fun t => occupiedNodes …) w.target` over `amoebaSystem`; `Space.nodes` 865 is never used | In Gmyr2020Tile, one finite-state agent moves passive tiles. Here every tile is an active oblivious particle under the weak scheduler, the filler values of the other axes. |
| `.threeD` (1: hybrid `space`) | assembleT | **c / vacuous: no instance is admitted** | MatterTeam 171 | `\| .hybridShapeFormation => axes.space = .twoD` is false | Every claim holds vacuously and every lower bound is vacuous. The file comment (164-166) says this is deliberate. |
| `.threeD` (29 other variants) | — | c (filler) | — | — | Harmless. |

###### faultBudget
| value | builder | class | where | evidence | remarks |
|---|---|---|---|---|---|
| `0` (31) | assembleT | a | `MatterFaults.holdsRun` 1221-1225 (`budget = 0`), `faultsConsistent` | The model is fault-free | — |

---------------------------------------------------------------------------------------------------

##### Suspicious findings, ranked by severity

**F1 (high). Matter: `algorithm .randomized` is ignored, and the runs are deterministic.**
- Variants (8): alignment `stochastic`, bridging `stochastic`, compression `stochastic`, separation `stochastic`, coating `universal`, LE `randomized_chirality`, LE `randomized_stationary`, shape-formation `universal`.
- The program `compute` is a plain function, `axes.algorithm` is read only in `axesToAssumptions` (Matter.lean 1049), and `Randomness.rule` (731) is unused.
- Upper bounds become deterministic claims; these are stronger and often false (for example, randomised leader election of anonymous particles). A lower bound or impossibility proved here does not transfer.
- This is the "randomized model with no probability" defect class. No row is proved yet (STATUS: 0 proved in these families), so the defect is latent.

**F2 (high). Matter: the orientation is re-chosen by the adversary every round.**
- `MatterEnv` 1244 constrains `e.adv t` at each `t` separately, and nothing makes a particle's orientation persistent.
- Consequences:
  - Constant-memory particles (19 variants) cannot keep port labels between activations.
  - `.direction` (stationary_direction, strong) and `.full` (oblivious_direction, sequential) are **vacuous**: with one active particle per round (`IsSequential`), the agreement between particles constrains nothing, so these variants behave as `.none`. `FullOrientation` does not even force `flip = false`.
  - `.full` with weak (silbot_line): the adversary may play singleton rounds, so correctness must hold against a frame with no orientation at all.
- Impossibility results become too easy, and upper bounds become too hard.

**F3 (high). Matter, oblivious leader election: the goal cannot be met when n ≥ 2.**
- `Admissible .oblivious` forces `k ≤ 1` (1168), so every particle is always in the same state.
- `leader : Fin k → Prop` (1142) is a function of that state, so all particles or none believe they are the leader.
- `ExecutionGoal` requires exactly one leader (`LeaderElectionAmoebots/Goal.lean` 1000-1012).
- Variants: LE `silbot` (D'Angelo LESC, O(n)), `silbot_holes` (CHLE, O(n²)), `oblivious_direction`.
- The survey's positive claims there are unprovable for a reason in the model's shape; in the SILBOT papers the leader is identified by its position or configuration.

**F4 (high/medium). Matter `memory .constant` has no local communication.**
- `toAlgorithm` (1198-1199) passes `fun _ => none` as the neighbours' flags and drops the flags written.
- 19 variants. Amoebot algorithms (leader election, shape formation, coating) depend on these flags. Lower bounds proved here would not transfer. This is documented in the file (186-193) but not repaired.

**F5 (medium). Matter `scheduler .weak` is fair SSYNC, not asynchronous, and allows collisions.**
- `holdsRun_of_fair` (611) shows that `MatterAsync.holdsRun` is implied by `e.sched.Fair`. The asynchronous trace condition adds nothing, because `e` must itself satisfy `step_eq`.
- Simultaneously active particles can expand into the same node (old-snapshot check in `moveFrom`). Exclusion is proved only for strong/sequential.
- 13 variants: rotation/sliding are centralised and unaffected, so the affected ones are coating silbot, hybrid ×2, LE silbot / silbot_holes / stationary_chirality / asynchronous, scattering ×2, SF silbot_chirality / silbot_line.
- In the same engine, `.strong` is identical to `.sequential` (333); this is low severity and defensible.

**F6 (medium). UD `timing .async` in `model_static_ring` (the atomic engine) is SSYNC with instantaneous moves.**
- See `Conf.next` 218-227 (one shared snapshot, no transit, strong multiplicity).
- `static_claim_assembled` (O(k log n) bits, O(n) time) and the moves lower bounds (`MovesLower.lean` 683-821) are stated over this model.
- The real asynchronous model is only in `model_static_ring_fifo`, which carries `static_ring_1` / `static_ring_1_moves`.
- So upper bounds over `model_static_ring` hold against a weaker adversary than the variant names. Lower bounds are fine only if they do not use simultaneous activations (I did not check this).

**F7 (medium). Matter `connectivity .mayDisconnect` places no end condition.**
- The endpoint `T` is the program's own `p.bound` (1334, 1375), so `bound := 0` reduces it to initial connectivity.
- Variants: LE `deterministic_chirality`, SF `silbot_line`.

**F8 (medium). Matter `space`, hybrid-shape-formation.**
- `twoD` (`planar`) is read as an amoebot system: tiles are active oblivious particles under the weak scheduler, instead of one agent moving passive tiles.
- `threeD` (`space`) admits no instance (MatterTeam 171), so its model is vacuous.
- No row is proved (STATUS: 0 of 6).

**F9 (low/medium). Centralised-transformations ignore `connectivity .connected`.**
- This is the family's level-0 value. `RunGoal` and `RotationMove` (`CentralisedTransformations/Goal.lean` 358-361, `Problems/Other.lean` 220-222) do not require the intermediate shapes to be connected.
- It is relevant only if the survey's rows for Michail2019 are connectivity-preserving transformations. I did not check this.

**F10 (low). Broadcast: the algorithm receives the footprint `G`** (`BAlgorithm.step n G …`, line 245, and `next` 264). Das2026 says the agents "do not know the dynamic network G in advance". This only makes upper bounds easier; the paper's centralised description arguably assumes the topology is known.

**F11 (low, documented).** BlackHole `.async, .none, .arbitrary` (async_whiteboards, tokens): the goal is the covering walk, not the location of the hole (`coverGoal` 412-415; justified in `proof/bhs-goal-repair.md`). This is a reading of the goal, not of an axis.

**No defects found in:** CollisionFree (vision, delay, pebbles, coverage are all given semantics; the oracle's knowledge of the wake-up schedule matches the source), DecidingAgents, EnergyDelivery, BlackHole's timing, marking and knowledge, and Broadcast's `oneInterval` (a real adaptive adversary choosing a connected spanning subgraph each round, which the agents must move along).

###### Not verified
- Whether any proved theorem relies on the defects in F2 or F5. The Matter families have no proved rows, so I did not look.
- Whether the UD moves lower bound over the atomic engine uses simultaneous activations.
- The survey's exact connectivity requirement for centralised-transformations.
