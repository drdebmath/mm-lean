# Dispersion: the next rows (11 Nov 2026)

Progress note of the dispersion lane (implementation sub-agent).  Saved as the work goes; a later
section supersedes an earlier one.

Counts at the start (`site/build_progress.family_counts('dispersion')`):
`proved 17, restricted 21, pending 0, vacuous 55, stated 78`.

## 1. The engine, read for these rows

* Generated models: `Models.model_<v> = assembleT axes_<v> familyGoal` = `assembleUniform` (no
  `bound-n`): one index-free `GraphUniformProgram` for every team; the label is part of the
  instance, readable on co-located agents, **not storable** in the fixed data (it can be copied
  into the optional ℕ register, `usesReg`, which is then measured).
* `bigO f` is `≤ C·f + C`; `ClaimT M a c b t` = one program, one `C`, inhabited covered class,
  bounds and goal on every covered instance.  `NeedsOmega(Time)T` has the growth clause.
* The `randomness` axis is **not read** by the graph engine (`Assemble/GraphAgents.lean`): the
  `randomized` variants run deterministic programs; with `ids = anonymous` all labels are equal.

## 2. The ranked table of the real STATED / restricted rows

Legend of "program": **TW** = the new tour walker (this lane, §3); **GDFS** = group DFS;
**CDFS** = covering DFS; **ROT** = rotor-router; **KA-merge** = DFS from arbitrary starts with
merging groups (Kshemkalyani–Ali; needs the group's identifier in a register).

### Rank A — met by a small new program (this lane)

| row | slots (team; memory; time; model) | program |
|---|---|---|
| `Kshemkalyani2025Almost_ring_1` | every team; `O(log k)`; `O(k)`; `model_ring` | TW: a walker leaves by the port after its entry port (on a ring: straight on); smallest-label walker settles on a node without a settled agent. ≤ k rounds, O(1) bits |
| `Augustine2018Tradeoffs_ring_0` | `k = n`; `O(log n)`; `O(n)`; `model_ring` | TW (as above) |
| `optimal_time_ring` | claim `O(log k)`, `O(k)` ∧ `Ω(k)` time; `model_ring` | TW + existing `RingTimeLower` discharge |
| `Kshemkalyani2025Almost_tree_1` | every team; `O(log(k+Δ))`; `O(k)`; `model_tree` | TW (on a tree the walk is an Euler tour; ≤ 2k rounds) |
| `Augustine2018Tradeoffs_tree_0` | `k = n`; `O(log n)`; `O(n)`; `model_tree` | TW |

### Rank B — need a substantial new program (not attempted here)

| row | slots | smallest program that would meet it |
|---|---|---|
| `Kshemkalyani2021NearOptimal_base_4`, `async_1` | every team; `O(log(k+Δ))`; `O(min(m,kΔ))` | KA-merge (sync; async version for `async_1`) |
| `Kshemkalyani2019Efficient_base_1`, `async_0` | every team; `O(k log Δ)`; `O(m)` | KA-merge |
| `Kshemkalyani2019Fast_base_2` | every team; `O(log n)`; `O(min(m,kΔ) log k)` | KA-merge |
| `Augustine2018Tradeoffs_base_0` | `k = n`; `O(log n)`; `O(mn)` | KA-merge, or a cover-time bound for ROT (`O(mn)` plausible) |
| `Kshemkalyani2025Almost_base_6`, `optimal_time_base`, `global_1`, `optimal_time_global`, `async_3`, `async_2`, `optimal_time_async` | every team; `O(log(k+Δ))`; `O(k)` (resp. `O(k log k)`) | KA-merge + the `O(k)` probing of [Kshemkalyani2025Almost] (sync; async) — the hardest |
| `Sudo2024NearLinear_base_5`, `rooted_1` | `O(log(k+Δ))`; `O(k log k log min(k,Δ))`, `O(k log min(k,Δ))` | Sudo et al.'s probing DFS (rooted first) |
| `Kshemkalyani2022GlobalJ_global_0` | every team; `O(log(k+Δ))`; `O(kΔ)` (global comm.) | KA-merge (global comm. makes merging easier) |
| `Augustine2018Tradeoffs_tree_rooted_0` | `k = n`, rooted tree; `O(log n)`; `O(D²)` | Augustine–Moses' tree algorithm (split the group over subtrees) |
| `lb_Disser2020General_tree_0`, `tree_rooted_0` | `Ω(D²)` time | Disser et al.'s lower-bound argument (hard), plus a same-model solver (TW / GDFS exist) |
| `Kshemkalyani2020Grids_grid_0`, `Banerjee2024UnorientedGrids_grid_1`, `Himani2025TriangularGrids_grid_2`, `Kumar2026Grid_grid_oriented_0`, `optimal_time_grid_oriented` | grids; `O(log k)`/`O(log n)`; `O(min(k,√n))`, `O(√n)`, `O(√k)` | grid-specific algorithms |
| `Pattanayak2021Tolerating_crash_0`, `Chand2023FaultTolerant_crash_1`, `Pattanayak2023Spite_crash_2` | crash `f = 1`; `O(log(k+Δ))` etc.; `O(min(m,kΔ))`, `O(k²)` | crash-tolerant DFS (CrashRotor has no time bound) |
| `Banerjee2024UnorientedGrids_crash_grid_0`, `crash_grid_oriented_0`, `Banerjee2025OrientedGridsFT_crash_grid_oriented_1` | crash grids; `O(√n log n)`, `O(√n)` | crash-tolerant grid algorithms |
| `Kshemkalyani2020Dynamic_dynamic_global_0`, `Saxena2025Balanced_dynamic_global_2`, `optimal_time_dynamic_global` | 1-interval dynamic, global comm.; `O(log k)`/`O(log n)`; `O(k)` | KS dynamic algorithm (needs a dynamic-graph run model in the engine) |
| `Agarwalla2018DynamicRings_dynamic_ring_0`, `Mondal2025DkDDynamicRing_dynamic_ring_1`, `Mondal2025SimulatingChirality_dynamic_ring_2`, `optimal_time_dynamic_ring`, `optimal_memory_dynamic_ring` | dynamic rings | ring algorithms that survive a missing edge per round (TW does not: the adversary can block the only walker) |
| `Molla2021ByzantineGraphs_byzantine_0`, `strong_byzantine_0`, `Moses2024Shepherd_strong_byzantine_1`, `Molla2020WeakRing_byzantine_ring_0`, `Banerjee2025OrientedGridsFT_byzantine_grid_0`, `optimal_time_byzantine_{ring,grid}` | Byzantine | open even for a solver (see `dispersion.md`, "The Byzantine time rows") |
| `Gorain2022Silent_silent_0`, `Das2025SilentRing_silent_ring_0` | communication `none` | silent algorithms using the count at the node and the label bits |

### Rank C — blocked by a model or generator defect (fix in §5)

| row | defect |
|---|---|
| `lb_Augustine2018Tradeoffs_{base,rooted,async,ring,tree,tree_rooted,crash}_1`, `…_byzantine_2`, `lb_Kshemkalyani2020Grids_{grid,grid_oriented}_1` (restricted), `lb_Kshemkalyani2022GlobalJ_global_1`, `lb_Italiano2022Directed_directed_4`, `lb_…_directed_hop_3`, `lb_Kshemkalyani2020Dynamic_dynamic_global_1`, `lb_Kshemkalyani2020Grids_crash_grid{,_oriented}_1`, `lb_Augustine2018Tradeoffs_byzantine_grid_1`, `optimal_memory_{ring,grid,grid_oriented,dynamic_global,crash_grid_oriented,tree_rooted}` | identifier convention (`dispersion-shape-2026-11-05.md` §4.3): the label is free and uncounted.  On the ring the generated `Ω(log k)` memory row is in fact **false** in the generated model: TW uses `O(1)` bits on every ring (§3) |
| `Molla2019Randomness_more_agents_{0,1}`, `lb_Molla2019Randomness_more_agents_0`, `Molla2019Randomness_anonymous_randomized_0`, `Das2021MemoryOptimal_anonymous_randomized_1`, `lb_…_anonymous_randomized_{0,1}`, `optimal_memory_anonymous_randomized` | the engine reads no coin (`randomness` not modelled) and anonymous labels are constant, so two co-located agents with the same memory never separate: the result rows are unprovable, the lower bounds have no solver |
| `lb_Kshemkalyani2020Dynamic_dynamic_{0,1}`, `optimal_{memory,time}_dynamic` | `QuestionOnT` impossibility on 1-interval dynamic graphs: needs the dynamic-edge adversary of the engine to be checked (not examined in this lane) |
| restricted `byzantine_0`, `strong_byzantine_0`, `byzantine_ring_{0,1}`, `byzantine_grid_0`, `dynamic_ring_0` lower bounds | no uniform solver (open, see the tracker) |
| restricted `directed_{0,1}`, `directed_hop_0`, `dynamic_global_1`, `base_3` (`PROVED (WEAKENED)`) | the generated time (and for `directed` memory) slots are `Bound.finite`: the generator did not read the bound; they become plain only after the generator carries it |

## 3. The tour walker (TW) — this lane

(see the following sections for the Lean files and status)

### 3.1 Ring rows — DONE (11 Nov 2026)

Files: `Survey/Dispersion/TourWalk.lean` (program, abstract run, `passed`, `uniq`,
`card_passed_le`, `ent_valid`, `final`), `TourWalkRing.lean` (`ring_nodup`,
`Run.all_settled_ring`: every agent settled after `k` rounds), `TourWalkRows.lean` (engine bridge
`toRun`, `Settling`, `walk_time_le_of`, `walk_bits_le`, `degree_eq_H`, rows).

Proved exactly as generated over `model_ring` (axioms `propext, Classical.choice, Quot.sound`):
* `TourWalkRows.obligation_Kshemkalyani2025Almost_ring_1_walk` — `O(log k)` bits (≤ 3), `O(k)`
  rounds (≤ k);
* `TourWalkRows.obligation_Augustine2018Tradeoffs_ring_0_walk` — `k = n`, `O(log n)`, `O(n)`;
* `TourWalkRows.obligation_optimal_time_ring_walk` — the claim above and
  `RingTimeLower.obligation_lb_Kshemkalyani2019Efficient_ring_0_generated` (solver in the same
  model: the tour walker, or `solver_ring`).

Build: `LEAN_NUM_THREADS=2 lake build MobilityMatters.Survey.Dispersion.TourWalkRows` — exit 0.

Side remark (a model-shape fact, not booked): the tour walker uses ≤ 3 bits on every ring, so the
generated `lb_Augustine2018Tradeoffs_ring_1` (`Ω(log k)` bits) and `optimal_memory_ring` are
**false** in `model_ring` (identifier convention, §5).

### 3.2 Tree rows — DONE (11 Nov 2026)

File `TourWalkTree.lean`: arcs, the tour step `Succ` and its injectivity, the orbit closure
(`rev_mem` via Mathlib's bridges of an acyclic graph, `next_mem`, `port_mem`, `orbit_all`),
`card_arcs_tree` (`2 (n - 1)` arcs), `arcs_distinct` (no arc twice in the first `2 (n - 1)`),
`pairs_le_tree` (sharp: `2 (|S| - 1)`), `Run.all_settled_tree` (all settled after `2 k` rounds).

Proved exactly as generated over `model_tree` (axioms `propext, Classical.choice, Quot.sound`):
* `TourWalkRows.obligation_Kshemkalyani2025Almost_tree_1_walk` — `O(log(k+Δ))` (≤ `log₂ D + 4`),
  `O(k)` (≤ `2k`);
* `TourWalkRows.obligation_Augustine2018Tradeoffs_tree_0_walk` — `k = n`, `O(log n)`, `O(n)`.

Build: `LEAN_NUM_THREADS=2 lake build MobilityMatters.Survey.Dispersion.TourWalkRows` — exit 0.

### 3.3 Dynamic rings — DONE (11 Nov 2026)

The graph engine does **not** model `1-interval` dynamics (`Assemble/GraphAgents.lean`, the list
of values the engine cannot express): `model_dynamic_ring` has static rings.  File
`TourWalkDynamicRing.lean`:
* `obligation_lb_Mondal2025DkDDynamicRing_dynamic_ring_0_generated` / `…_nonvacuous` — `Ω(n)`
  rounds with `k = n`, over the generated model, constant `c = 2` (`full_ring_time`), solver
  `solver_dynamic_ring` (tour walker).  Sound for the survey: a static ring is a dynamic ring
  whose adversary removes nothing.  **Plain PROVED** (was PROVED (SUB-FAMILY)).
* upper rows proved **as generated but over static rings only** (`…_static`), booked
  `PROVED (STATIC ENGINE)` (restricted): `Agarwalla2018DynamicRings_dynamic_ring_0`,
  `Mondal2025DkDDynamicRing_dynamic_ring_1`, `Mondal2025SimulatingChirality_dynamic_ring_2`,
  `optimal_memory_dynamic_ring`, `optimal_time_dynamic_ring`.  The tour walker is not a dynamic
  ring algorithm (an adversary blocks a lone walker by removing the edge ahead every round).

### 3.4 Tracker (11 Nov 2026)

`verify/survey/dispersion.md` row lines updated: `ring_0`, `ring_1`, `optimal_time_ring`,
`tree_0`, `tree_1`, `lb_Mondal2025DkDDynamicRing_dynamic_ring_0` → `PROVED`;
`dynamic_ring_0`, `dynamic_ring_1`, `dynamic_ring_2`, `optimal_memory_dynamic_ring`,
`optimal_time_dynamic_ring` → `PROVED (STATIC ENGINE)`.
Counts: before `proved 17, restricted 21, stated 78`; after `proved 23, restricted 25, stated 68`.

## 5. Fixes needed (owned by other lanes)

1. **Identifier convention for memory** (`dispersion-shape-2026-11-05.md` §4.3, still open).  New
   evidence: the tour walker uses ≤ 3 bits on every ring of `model_ring`, so the generated
   `lb_Augustine2018Tradeoffs_ring_1` (`NeedsOmegaT bits (log₂ k)`) and the lower half of
   `optimal_memory_ring` are **false** in the generated model (not added to the library: a
   refutation from the model's shape).  Fix in `formalize.py`/assembler: a variant reading in
   which the label is written into the agent's initial memory and counted (`GridMemory`'s
   counted-ID convention), or state these rows over the papers' model only.
2. **Dynamics** (`Assemble/GraphAgents.lean`, `graphAgentSystem`): `1-interval` / `temporal`
   are not assembled, so `model_dynamic`, `model_dynamic_ring`, `model_dynamic_global` are static.
   Consequences: the `dynamic-ring` upper rows are provable only over static rings (booked
   `PROVED (STATIC ENGINE)`); `lb_Kshemkalyani2020Dynamic_dynamic_{0,1}` and
   `optimal_{memory,time}_dynamic` (`QuestionOnT … atLeast 5`, an impossibility on 1-interval
   connected graphs) are **false** in the static model (the rotor program solves every static
   connected graph: `UniformRotorSolver.rotor_meets`).  Fix: an environment that chooses, per
   round, the set of present edges (connected in every round for `1-interval`), with the moves
   through a missing edge blocked.
3. **Randomness and anonymity**: `randomness` is not read by the graph engine and anonymous
   labels are constant, so `more_agents_{0,1}`, `anonymous_randomized_{0,1}` are false in the
   generated model (two co-located agents with equal memory never separate) and their lower
   bounds have no solver.  Fix: a coin in the view (an adversary-independent random sequence per
   agent) and a success-probability goal.
4. **Communication**: `global` and `h-hop` are read as `local` by the engine.  Not blocking any
   row of this lane, but the `global`/`dynamic-global`/`directed-hop` upper rows are then
   harder than the source's (no global reads).
5. **Generator: dropped bounds** (rows `PROVED (WEAKENED)`): `base_3`, `directed_{0,1}`,
   `directed_hop_0`, `dynamic_global_1`, `dynamic_ring_2` have `Bound.finite` time slots
   (`directed_*` also memory); they become plain only when the generator emits the source's
   bound and a program meets it.

## 6. Next smallest program (not started): the ID-DFS walker

For `Kshemkalyani2019Efficient_base_1` (every team, `O(k log Δ)` bits, `O(m)` rounds) — and, with a
crash-tolerant settle rule, a candidate for `Pattanayak2023Spite_crash_2` (`O(k log(k+Δ))`,
`O(min(m,kΔ))`).  Each walker runs its **own** DFS of the settled region, using the labels of
the settled agents as node identifiers: its ℕ register holds a bitmask of the visited labels (`k`
bits) and the stack of parent ports (`≤ k` digits in base `D + 1`; a top-level `Nat.pair` only —
Mathlib's `Encodable` list code is exponential in the length).  The scan resumes at
`arrival port + 1` (as in the group DFS), so the stack needs only parent ports.  On an empty
node: settle if smallest, else wait one round (the node is then settled, with a readable label).
Time `≤ 2·min(2m, (k−1)Δ) + 2k`; correctness: a finished scan of the root makes the visited set
closed under adjacency, i.e. all `n` nodes settled by `≤ k − 1` others.  Estimated size: the
`GroupDFSRun` invariant (≈ 1100 lines) plus the register coding and its `registerBits` bound
(≈ 500) plus the bridge (≈ 300).

## 7. Files and imports

New files (all under `MobilityMatters/Survey/Dispersion/`): `TourWalk.lean`, `TourWalkRing.lean`,
`TourWalkTree.lean`, `TourWalkRows.lean`, `TourWalkDynamicRing.lean` (1821 lines, no `sorry`, no
`native_decide`).  Imports to add to `MobilityMatters.lean`:
`MobilityMatters.Survey.Dispersion.TourWalk`, `…TourWalkRing`, `…TourWalkTree`, `…TourWalkRows`,
`…TourWalkDynamicRing` (the last imports the others).
Build: `LEAN_NUM_THREADS=2 lake build MobilityMatters.Survey.Dispersion.TourWalkDynamicRing` (and
the four others) — exit 0.

## 8. ID-DFS walker — in progress (session of 11 Nov 2026, after commit 7badb873)

Design (one program for `base_1` and `crash_2`; crash-tolerant through a parity bit, as
`CrashRotor`):
* record `IDDFS.St` = `set, par, md (explore?), rp : Option ℕ, nx, vis : ℕ (bitmask), stk : List ℕ`,
  in the register (`enc D` / `dec D`; stack in base `D + 2`); data `Fin 1`, entry `none`.
* every round flips `par`.  Settled: stay.  Non-settled, no settled agent visible: settle iff
  smaller than every co-located agent showing the same parity, else stay.  Settled agent `x`
  visible: explore mode: probe port `nx` (rp := arr nx, nx+1) or, scan done, pop (leave by the
  parent port, nx := arr p + 1); probe mode: `x ∈ vis` → back by `rp` (explore), else
  `vis += x`, push `rp`, nx := 0, explore (stay).
* proof: per non-crashed walker, invariant at explore rounds (stack of nodes, visited agents
  `VS`, scan counts `sc`); each step ≤ 4 rounds raises `∑ sc` by one; `∑ sc ≤ ∑_{v∈V}(deg+1)`;
  an empty stack with the root scanned makes `V` closed → `n ≤ k − 1`.  Waiting at an empty node
  lasts ≤ 2 rounds (one of two consecutive rounds shows the crashed agent with the wrong parity).
* files: `IDDFS.lean` (record, coding, rule, program), `IDDFSRun.lean` (abstract run with ≤ 1
  crash), `IDDFSInv.lean` (invariant, time), `IDDFSRows.lean` (engine, memory, rows).
* status: `IDDFS.lean`, `IDDFSRun.lean`, `IDDFSInv.lean` build (exit 0): the abstract theorem
  `IRun.disperses` (agents that never crash end on distinct nodes and stay, from round
  `3 + 4 (B + 1)`, `B` bounding `∑ sc`; `sum_bound_deg`: `B = ∑ deg + k`; `sum_bound_team`:
  `B = k (D + 1)`).  Next: `IDDFSRows.lean` (engine bridge, register bound, rows).
* `IDDFSEngine.lean` (engine bridge `toIRun`, `inv_all`) and `IDDFSSolver.lean` (`id_solves`,
  `id_time_le ≤ tEnd = 3 + 4 (min (∑deg + k) (k(D+1)) + 1)`, `id_bits_le ≤ ⌈log₂(D+1)⌉ + regB`,
  `mem_le`, `tEnd_le_edges ≤ 12 m + 11`, `tEnd_le_min ≤ 12 min(m, kD) + 19`) build (exit 0).
  Axes: comm ≠ none, faults none or crash with budget ≤ 1, unique ids, k ≤ n, connected, sync.
  Note: the fix-queue lane is moving the models to `assembleTCounted` (labels counted:
  `+ labelCharge ≤ ⌈log₂ k⌉` bits); `mem_le` already absorbs `⌈log₂ k⌉`.  Next: `IDDFSRows.lean`.
* **DONE (11 Nov 2026).** `IDDFSRows.lean`: `obligation_Kshemkalyani2019Efficient_base_1_iddfs`
  (over `model_base` = `assembleTCounted`; bits `≤ 100 k log₂ D + 100`, time `≤ 12 m + 12`) and
  `obligation_Pattanayak2023Spite_crash_2_iddfs` (over `model_crash`, budget 1; bits
  `≤ 100 k log₂(k + D) + 100`, time `≤ 19 min(m, kD) + 19`), both exactly as generated, axioms
  `propext, Classical.choice, Quot.sound`.  Tracker lines updated (PROVED).  Counts after:
  `proved 25` (the restricted/stated counts also moved with the fix-queue lane's work).
  Files: `IDDFS.lean`, `IDDFSRun.lean`, `IDDFSInv.lean`, `IDDFSEngine.lean`, `IDDFSSolver.lean`,
  `IDDFSRows.lean` (2041 lines; import `…IDDFSRows`, which pulls in the rest).
  Rows examined and not met by this program: `crash_0`, `crash_1`, `base_2`, `base_4`, `global_0`
  (memory `O(log(k+Δ))`/`O(log n)`), `async_0` (asynchronous; the proof is synchronous),
  `crash_grid_*` (time `O(√n log n)` / `O(√n)`).

## 9. Group-merging DFS with O(log(k+Δ)) bits (session of 11 Nov 2026, after 7c1af981) — IN PROGRESS

### 9.1 The generated statements (re-read 11 Nov 2026, all over `assembleTCounted`)

| row | memory | time | variant | met by |
|---|---|---|---|---|
| `Kshemkalyani2021NearOptimal_base_4` | `O(log(k+Δ))` | `O(min(m, kΔ))` | base | KA'21 only (no log factor) |
| `Kshemkalyani2019Fast_base_2` | `O(log n)` | `O(min(m, kΔ) · log k)` | base | **Asvl** (Shintaku et al. 2020) |
| `Shintaku2020Knowledge_base_3` | `O(log(k+Δ))` | `O(min(m, kΔ, k²) · log k)` (restored 11 Nov) | base | **Asvl** |
| `Kshemkalyani2022GlobalJ_global_0` | `O(log(k+Δ))` | `O(kΔ)` | global (read as local by the engine) | KA'21 only |
| `Pattanayak2021Tolerating_crash_0` | `O(log(k+Δ))` | `O(min(m, kΔ))` | crash, f = 1 | crash-tolerant KA'21 |
| `Chand2023FaultTolerant_crash_1` | `O(log(k+Δ))` | `O(k²)` | crash, f = 1 | Chand et al. 2023 |

Every one of them needs a group-merging DFS with the DFS state stored in the settled agents
(`O(log(k+Δ))` bits forbid the walker-private visited set of `IDDFS`).  The ones without a
`log` factor need the master-node/collapse machinery of KA'21 (`papers/Kshemkalyani2021NearOptimal.pdf`,
§§3–4: size-based subsumption, `Y_branch`/`Y_trunk` collapse, cycles of the meeting graph),
far larger than Asvl.  **Plan: formalise Asvl first** (rows `base_2`, `base_3`), then decide on KA'21.

### 9.2 Asvl (Shintaku, Sudo, Kakugawa, Masuzawa 2020, `papers/Shintaku2020Knowledge.pdf`, Alg. 2)

Record: `mode ∈ {L, Z, S}`, `slot` (round mod 4), `lv` (level, ≤ log₂ ℓ + 1), `leader` (a
label), `last` (a port: the rotor of a settled agent = the port the DFS last left by), `port`
(the last arrival port of a leader), `pin` (arrival port of the previous move, or none).  Strength:
`(lv, leader)` lexicographic.  At a node: `amax` = the strongest leader if it is among the
strongest agents, else the settled agent.  Rules: weaker leaders become zombies; with ≥ 2 agents:
a leader `amax` raises its level when a zombie of its level is there, settles a zombie on an
unsettled node, captures a weaker settled agent (makes it a minion: copies `lv, leader, port`),
backtracks when the minion's `last ≠ port`, else in slot 0 leaves by `port + 1` (rotor step,
`last := port + 1`); with no leader, zombies leave by `av.last` in slots 2–3 (weak) or slot 2
(strong).  Last pointers of a leader's minions lead to the leader (stack nodes point down, finished
nodes point to their parent), so zombies chase the strongest leader they saw.

### 9.3 Proof plan (each item a lemma group; the paper's proofs are sketches)

1. **Rule layer** (`AsvlRule.lean`): record, coding in the register (`Nat.pair`, sizes
   `O(log(k + D) + log lv)`), the deterministic rule (`amax` by maximal strength, the zombie that
   settles = the smallest label), program, admissibility, well-formedness preserved.
2. **Engine bridge** (`AsvlEngine.lean`): as `IDDFSEngine` (decoded records, `obs`), synchronous,
   fault-free.
3. **Basic invariants**: one settled agent per node, settled agents never move, strength of a
   settled agent never decreases, a leader's `leader = label`, levels ≤ `log₂ ℓ + 1` (each level
   `i ≥ 1` reached by ≤ `ℓ / 2^{i-1}` leaders), `last < deg`, the paper's Lemma 3 (dispersed ⇒
   stable).
4. **The DFS of one leader** (paper Lemma 5): between level changes, the minions of a leader `l`
   form a DFS tree whose stack is linked by `last` and whose finished nodes point to their parent;
   `l` makes ≤ `4 m'` moves per DFS, `m' = min(m, kΔ/2, k²)` (the scans of a node lead to distinct
   minions, ≤ `k` of them).
5. **Chasing** (Lemmas 6–7): from a zombie of virtual level `i`, the `last` path to a leader of
   level `≥ i` has length ≤ `2k`; weak zombies gain one node per 4 rounds on it.
6. **Time**: `L_min` rises within `O(m')`, so dispersion within `O(m' (log₂ ℓ + 2))`.
7. **Rows**: `base_3` (time `≤ C · min(m, kΔ, k²) · log₂ k + C`: for `k = 1` constant; for `k ≥ 2`
   `log₂ ℓ + 2 ≤ 3 log₂ k`), `base_2` (memory: ports `< deg ≤ n`, labels `< k ≤ n`).

### 9.4 Status (11 Nov 2026)

* Layer 1 **done**: `AsvlRule.lean` (record `Rec`, `Stronger`, `amaxL`, `settledOf`, `newLv`,
  `IsChosen`, `groupMove`, `zombieMove`, `ruleCore`; `rule = ruleCore ∘ eff` where `eff` makes a
  leader's `leader` its own label — the initial record cannot hold the label; coding `enc`/`dec`,
  `dec_enc`, `size_enc_le ≤ 8 size V`; `asvlProgram`, `actOf`).  Builds (exit 0).
* Layer 2 **done**: `AsvlEngine.lean` (`ARun`, `mvA`, `obsA`, `outA`; `engine_step`,
  `others_eq_obs`, `reg_eq`, `toARun` for synchronous fault-free admitted instances).  Builds.
* Known subtleties for layers 3–6 (found while re-reading the paper's proofs):
  - Lemma 1 (levels ≤ log₂ ℓ + 1) is argued by counting, but one zombie may let several
    same-level leaders level up if it is separated from its leader; the formal proof must use the
    virtual level (a zombie travels with its leader's group until it settles or chases), or bound
    the levels differently (levels ≤ log₂ k + 1 would suffice for the rows: `log ℓ ≤ log k`).
  - Lemma 5 ("performs a DFS correctly") must handle minions recaptured by stronger leaders
    while the DFS uses them; then the leader meets a stronger agent and dies (line 3), so the
    DFS invariant only has to hold until the first stronger agent is met.
  - Lemma 6/7 (chasing): the `last`-path from a minion to its leader has length ≤ 2 (#minions)
    (stack nodes point down, finished nodes point to their parent): this invariant is the heart.
* Layer 3, first group **done**: `AsvlBasic.lean` — case lemmas of the rule (`rule_slot`,
  `rule_settled`, `rule_mode_S`: an agent settles only as the `IsChosen` zombie of the strongest
  leader on a node with no settled agent, and stays), and on `ARun`: `slot_eq` (slot = t mod 4),
  `set_step`/`set_le` (settled agents never move), `settles`, `allE_eq` (all agents read the same
  multiset `nodeE` of their node), **`uniq`** (at most one settled agent per node).  Builds.
* **Next** (layer 3, second group): a leader's `leader` is its label (`eff` makes this
  definitional for the rule); strengths of settled agents never decrease; `last < deg` and
  `port, pin < deg` (for the register bound, `Bounded r (k + D + 2 + lv)`); the dispersed
  configuration is stable (paper Lemma 3: a node with one agent never moves it — check: a lone
  leader or zombie with `n = 1` stays; a lone settled agent stays).  Then layers 4–6 (DFS of one
  leader, chasing, time), which carry the real difficulty; then `AsvlRows.lean` for `base_2` and
  `base_3`.  Files so far: `AsvlRule.lean`, `AsvlEngine.lean`, `AsvlBasic.lean` (not imported
  by `MobilityMatters.lean` yet; no row booked).

### 9.5 Exact simulations (11 Nov 2026, `search/dispersion-asvl/`, a few CPU-seconds each)

`sim.py` replays the Lean rule (`AsvlRule.rule = ruleCore ∘ eff`) exactly; random connected
graphs (`n ≤ 16`, random port labellings, also complete graphs, stars, paths, cycles), random
teams, starts and labels.
* `stress.py` (63 000 runs): dispersion always reached and stable; time
  `T ≤ 7.7 · m′ (log₂ ℓ + 1)`, `m′ = min(m, kΔ, k²)`; max level `≤ log₂ ℓ + 1`.
* `chase.py` (62 000 runs): **paper Lemma 6 path invariant holds** — from every zombie standing
  without a leader, the `last` ports of settled agents lead (through settled nodes only) to a
  leader of level `≥ VL(z)` in `≤ k/2` steps.
* `invs.py` (60 000 runs): P1′ (a settled agent not co-located with its own leader points by
  `last` to a node holding an agent of level `≥` its own) holds; **the unrestricted P1 is false**
  (the root of a DFS has `last = 0`, a fake port, until the leader's first move — counterexample
  at round 1 of the first run; harmless since the leader is still there); P4 (no zombie on an
  unsettled node without a leader), P6 (settled strength never decreases), P7 (`last < deg`) hold.
* `levels.py`: the tempting "≥ 2^i agents have level ≥ i" is **false** (a level-2 leader with one
  minion: 2 agents of level ≥ 2); `levels2.py` (30 000 runs): the paper's counting form of
  Lemma 1 (at most `ℓ / 2^{i−1}` agents reach level `i` as leaders) holds.  A proof must use that a
  zombie, once it has let a leader level up, travels with an agent of higher level until it
  settles (all non-settled agents of a node take the same move: "cohesion").
* Layer 3, second group **done** (11 Nov 2026): `AsvlCohesion.lean` — `moveOf`,
  `ruleCore_move`/`rule_move` (the move of a non-settled agent depends only on the agents of its
  node), `ARun.move_eq`, **`ARun.cohesion`** (non-settled agents of a node move together),
  `Fields` (`leader < k`, `slot < 4`, `last ≤ D + 1`, `port, pin ≤ D`) with `ruleCore_fields`,
  **`ARun.fields`** (every record, every round), **`ARun.stable_step`/`ARun.stable`** (paper
  Lemma 3: distinct positions are never left).  Builds (exit 0).  Remaining for the register:
  a bound on `lv` (paper Lemma 1).
* **Level bound: proof plan (simpler than the paper, gives `lv ≤ log₂ k`, enough for both rows).**
  `R_i(t)` = agents that were leaders of level `≥ i` at some round `≤ t`.  When a leader `l` rises
  from `i` to `i+1` at round `t` it is the strongest leader of its node and some other non-settled
  agent `z` of level `i` stands there (its *victim*); `z` is a non-leader from `t+1` on and was a
  leader of level `i` (a zombie's level is the level it had as a leader), so `z ∈ R_i \ R_{i+1}`.
  **Shielding**: from `t+1` on a victim is settled or shares its node with a non-settled agent of
  level `≥ i+1` (cohesion keeps them together; when that agent settles, the strongest leader of
  the node, of level `≥ i+1`, stays).  Hence a victim is never used twice (its level-`i` user
  would not be the strongest), two users of one round have distinct victims (one strongest leader
  per node), and `2 |R_{i+1}(t)| ≤ |R_i(t)|`, so `|R_i| ≤ k / 2^i`.  Settled agents copy leader
  levels, zombies keep theirs: every level is `≤ log₂ k`.  (Ghost: a growing victim set `Vic_i(t)`
  with `|R_{i+1}(t)| ≤ |Vic_i(t)|`.)
* Level bound, first part **done**: `AsvlLevel.lean` — rule facts (`newLv_cases`, `ruleCore_lv`,
  `ruleCore_L`, `ruleCore_Z`, `ruleCore_notL`, `ruleCore_amax`) and on `ARun`: `amax_self`
  (the strongest leader with `i`'s label is `i`), `L_step`, `notL_step`, `Z_step`, `amax_next`,
  `lv_step`/`lv_mono` (levels of non-settled agents never decrease), `Reached`,
  `reached_own` (a non-settled agent's level was reached by it as a leader), `reached_any`.
  Builds.  Next: the victim invariant (`VicOK`) and `2 |R (i+1)| ≤ |R i|`.
* **Level bound DONE** (11 Nov 2026): `AsvlLevel.lean` — `Rset`, `Vict` (victim of level `i`),
  `vict_step` (shielding kept), `rise` (a rise from `i` to `i+1` is made by the strongest leader of
  its node, which has a victim), `notL_of_amax`, `new_vict`, `vic_exists`, **`halve`**
  (`2 |R (i+1) t| ≤ |R i t|`), `pow_card`, **`two_pow_lv_le`** (`2 ^ lv ≤ k` for every agent and
  round: levels ≤ log₂ k — a cleaner statement than the paper's log₂ ℓ + 1, enough for both rows),
  **`reg_size`** (every register ≤ `8 size (k + D + 4)` bits).  Builds, no `sorry`.
  Note for `base_2` (memory `O(log n)`): `reg_size` is in `D`; an `n` version needs "every move is
  through a valid port" (then all stored ports are `< n`); `P7` in `invs.py` supports it.
* **Remaining (the time bound)**: layers 4–6 (one leader's DFS between level changes, chasing,
  `L_min` rises every `O(m′)` rounds).  These are the paper's Lemmas 5–7; the simulations
  (`stress.py`, `chase.py`) support the statements; no Lean yet.
* `valid.py` (30 000 runs): every move goes through a valid port (`mv < deg`).  The formal
  version needs care: in the branch "no strongest leader, no settled agent" a leader keeps a
  stale `port` (from its previous node); the invariant must show that this branch never holds a
  leader that later moves (a stronger zombie on an unsettled node always has its own leader there).
  This validity is needed both for the `O(log n)` register bound of `base_2` and for the time proof.
* **Status at the end of the session (11 Nov 2026):** `AsvlRule`, `AsvlEngine`, `AsvlBasic`,
  `AsvlCohesion`, `AsvlLevel` build (exit 0, no `sorry`).  Next session, in order: (a) move
  validity and port bounds `< n`; (b) the DFS invariant of one leader between level changes (the
  scan structure: parent = first arrival port, ports from the parent port + 1 to `last` scanned,
  finished nodes have `last` = parent port) — test it in `sim.py` first; (c) the `last`-path
  lemma (paper Lemma 6, `chase.py` supports `≤ k/2` steps); (d) the `L_min` argument (Lemma 7);
  (e) `AsvlRows.lean`.

### 9.6 Move validity: the core invariant (session of 11 Nov 2026, after 1944df42)

Validity is **not** a cheap local lemma: the leftover-`port` branch (no strongest leader, no
settled agent: a leader keeps the `port` of its previous node) is excluded only by a statement
about where zombies can stand, which depends on the chase.  Tested (`valid2.py`, `core.py`,
40 000 runs each, `n ≤ 16`, no violation), with `σ = (lv, leader)` of the `eff`'d record:
* **C1** (pointers point up): every settled `s` at `v` has a leader of strength `σ(s)` at `v`, or
  the node `nbr(v, s.last)` holds a leader or a settled agent of strength `≥ σ(s)`;
* **C2** (zombies are covered): every zombie `z` at `v` has at `v` a leader or a settled agent of
  strength `≥ σ(z)`;
* **C3**: `s.last < deg v` for every settled agent;
* consequences: **V1** (on a node without a settled agent the strongest agent is a leader, so the
  leftover-`port` branch never holds a leader), **V2** (a leader's `pin`, or else `port`, is a
  valid port of its node), **V4** (a zombie with no leader never stands with a settled agent of
  lower level), hence every move is through a valid port.
Maintenance sketch (one combined induction, multi-node): C2 — a zombie moves either with the
strongest leader of its node (cohesion; that leader stays a leader and only gains strength) or
by `zombieMove` along `s.last` from a node whose settled `s` is `≥` it (by C2 and the level guard
of `zombieMove`), landing where C1 gives a leader/settled agent `≥ σ(s)`.  C1 — `s.last` changes
only (a) at a capture/settlement, set to the arrival port of the strongest leader `L` (exempt
while `L` stands at `v`), (b) at a forward move of `L` (then `L` stands on the target next round;
whatever happens there leaves a settled agent of strength `≥ σ(L)`: a minion visited, a capture,
a settlement, a stronger settled agent, or `L` waiting alone); targets only gain strength
(`settled strength monotone`).  The formal proof needs, for each round, the joint behaviour of the
agents at two nodes (`v` and the target): estimated 1 000–1 500 lines.  Not formalised yet.
* **Done (11 Nov 2026):** `AsvlStrength.lean` — `StrLe` (at least as strong), `strLe_iff`,
  `strLe_trans`, `ruleCore_settled_mono`, `eff_settled`, **`ARun.set_strength_mono`** (a settled
  agent never becomes weaker; the monotonicity C1 needs).  Builds, no `sorry`.
* **Next session starts here:** formalise C1–C3 (+ V1, V2) as one invariant `Core t` proved by
  induction on `t`.  Infrastructure to build first: for a node `u` and round `t`, the agents at
  `u` at `t + 1` are those at `u` that stayed plus those that moved into `u` (`pos_succ_cases`),
  and the cases of the rule for a settled agent (`rotor`, `capture`, `unchanged`) and for the
  strongest leader (`forward`, `bounce`, `wait`, `settle-a-zombie`).  Then layers 4b (one leader's
  DFS), 5 (chase path), 6 (`L_min`), `AsvlRows.lean`.

### 9.7 The core invariant: refined plan (session of 11 Nov 2026, after 817b450f)

Refinements found while planning the induction (σ = strength of the `eff`'d record):
* **NP (node persistence)**: if node `u` holds at round `t` a non-zombie (leader or settled)
  of strength `≥ X`, it does at `t + 1` (the settled agent stays and only gains strength; a
  leaving strongest leader leaves a settled minion of its new strength; a node with no settled
  agent keeps its strongest leader, which does not move).  NP needs C2 at `t` (through V1).
* **V1** from C2: a leader on a node without a settled agent ⇒ `amaxL ≠ none`; **settled-max**:
  `amaxL = none` with a settled agent ⇒ that agent is at least as strong as every agent there.
* **C1 must carry the waiting leader's port**: the exemption is "a leader `b` of strength `σ(s)`
  stands at `v` with `pin = none` and `port = some s.last`" (the window between a capture or
  settlement and the first forward move); otherwise the *target* clause holds, and the target
  clause persists by NP while `last` and `σ(s)` are unchanged.
* Work with `n ≥ 2` (then every node has a port, so `portOf = 0` of a fresh leader is valid);
  `n = 1` is trivial (one agent).
Next: rule-level case lemmas (`AsvlCases.lean`), then `Core` (`AsvlCore.lean`).
* **Done:** `AsvlCases.lean` — `ruleCore_pin` (`pin` = arrival port of the move),
  `ruleCore_settled_plain` / `_capture` / `_minion` (the three behaviours of a settled agent),
  `ruleCore_amax_rec`, `ruleCore_other_Z`, `ruleCore_other_S`.  Builds.
* **Core: the precise statement and case proof** (to be formalised in `AsvlCore.lean`, `n ≥ 2`):
  `Covered t u X` := some leader or settled agent on `u` has strength `≥ X`.
  C1(a settled): exemption [a leader `b` on its node with `σE b = σ a`, `pin b = none`,
  `port b = some a.last`] or `Covered t (nb v a.last) σ(a)`; C2(z zombie): `Covered t (pos z) σ(z)`;
  C3: `a.last < deg`; C4(leader): `portOf < deg`.  Step proof: V1 and settled-max from C2 via a
  maximal-strength agent of the node (key `lv · k + leader`); NP; C2 by the three cases of the
  zombie's node (strongest leader: travels with it; settled-max: stays or follows `last` into a
  covered node by C1, whose exemption is impossible there; neither: impossible); C1 by the cases
  newly settled / captured (exemption with the capturer, which stays) / minion forward (target
  covered by the leader) / unchanged (target by NP, or exemption kept: then the exempting leader
  is the strongest, `portOf = last`, slot ≠ 0, it stays); C3, C4 from C4 at `t` and `rev_valid`.
* **Done:** `AsvlCore.lean` part 1–2 — `sig` (strength as the rule reads it), `key`,
  `exists_max`, `mem_nodeE_sig`, `deg_pos` (n ≥ 2), `settledOf_node(_none)`, `card_nodeE`,
  `Covered`, `C2`, `amaxL_of_leader`, `amax_agent`, **`v1`**, **`settled_max`**, `allE_node`,
  `sig_settled`, `set_next`, `amax_stays`, `amax_sig`, **`np`** (node persistence).  Builds.
  Next: `Core` structure, `L_amax`, `c4_step`, `c3_step`, `c2_step`, `c1_step`, `core_all`.
* **Done:** `AsvlCore.lean` part 3 — `moveOf_amax_noS`, `moveOf_amax_S`, `moveOf_noamax_S`,
  `groupMove_cases`, `portOf_of_pin/_port/_eff`, `pin_next`, structure **`Core`** (c1–c4),
  **`L_amax`** (a leader after a round was the strongest leader of its node — the leftover-`port`
  branch is excluded), **`c4_step`**, `amax_port_lt`, **`c3_step`**, `covered_mono`,
  `zombie_next`, **`c2_step`**.  Builds.  Next: `c1_step`, `core_zero`, `core_all`.
* **CORE INVARIANT DONE (11 Nov 2026):** `AsvlCore.lean` — `groupMove_not_minion/_fwd/_wait`,
  `amax_facts`, **`c1_step`** (all five cases: newly settled, plain, minion forward, minion
  waiting with the exempting leader = the strongest leader, capture), **`ARun.core_all`**
  (`2 ≤ n → ∀ t, Core t`): C1 (pointers point up, with the waiting-leader exemption), C2 (zombies
  covered), C3 (`last < deg`), C4 (a leader's `portOf < deg`), hence V1, settled-max, NP and the
  exclusion of the leftover-`port` branch (`L_amax`).  Axioms: propext, Classical.choice,
  Quot.sound.  No `sorry`.
* Next: valid moves corollary (every move port `< deg`), stored ports `< n` (for `base_2`);
  then one leader's DFS (§9.3 item 4), the chase path (item 5), `L_min` (item 6), rows.
* **Done:** `vl_mono` (paper Lemma 4: a non-settled agent's virtual level never decreases), from
  Core + NP.  Builds.
* `dfsphase.py` (20 000 runs): a leader stays an *active* leader of one level for at most
  `7.7 m′` rounds (paper Lemma 5, constant ≈ 8 = 4 rounds per probed port × 2 cycles).
* **Plan for the next lemma group (one leader's DFS, `AsvlDFS.lean`)**, for a leader `l` that
  stays alive, active and of one level on `[t₀, t₁]`:
  - at slot-0 rounds its node's settled agent is its minion with `last = portOf l` (it arrived by
    a forward move: `last` was set to the port; by a bounce: `last` points to the bounced node;
    after a capture/settlement: `last := port`);
  - every forward move advances the rotor of one minion by one; a non-root minion's rotor makes at
    most one full turn (when it returns to the parent port, `l` leaves to the parent and only
    comes back by bounces, which do not touch the rotor); the root's rotor makes at most two turns
    (after one full turn every neighbour of every minion is a minion or stronger; a full minion
    region contradicts `k ≤ n`; a stronger neighbour kills `l` in the second turn);
  - minions only disappear by capture by a stronger leader, and `l` dies on its next visit;
  - a node is a minion of `l` at most once per level (no rediscovery: a node taken by a stronger
    leader kills `l`), so the probed ports number `≤ Σ_{≤ k nodes} deg ≤ min(2m, kΔ)` and `≤ k²`
    (each probed port of a node leads to a distinct node that is or was a minion);
  - hence within `8 m′ + O(1)` rounds `l` waits, rises or dies.
  Then the chase lemma (paper Lemma 6, `chase.py`: path `≤ k/2`), `L_min` (Lemma 7, using
  `vl_mono`), and `AsvlRows.lean`.

### 9.8 One leader's DFS: the refined argument (session of 11 Nov 2026, after 8c23ed0d)

`dfsinv.py` (20 000 runs, no violation): **D1** at a slot-0 round where a leader `L` keeps its
level and stands with a settled minion, the minion's `last = portOf L`; **D2** within one
(leader, level) regime every (node, port) pair carries at most one forward move of `L`'s group.

So **one pass suffices** (no second pass, unlike my earlier §9.7 sketch): the minion tree of `L`
at level `i` grows like the walker DFS of `IDDFS`, with the visited set stored in the nodes
(`visited` = settled with strength `≥ σ_L`):
* invariant at slot-0 rounds (explore states): stack `h = s₀, s₁, …, s_d = root`, tree `Tr`
  (nodes holding a settled agent of strength `≥ σ_L`: minions, or minions since captured by a
  stronger leader), scan counts `sc`; the rotor of a stack node that is still a minion points to
  the next stack node toward `h`; `e(v)` = the port by which `v` was entered; the ports
  `e(v)+1, …, e(v)+sc(v)` of `v` have been probed and lead into `Tr`; finished nodes have
  `sc = deg` and rotor `e(v)`; the root's ports `e+1, …, e+deg` are all its ports;
* one 4-round cycle: forward move at slot 0 through `q = rotor + 1`; at slot 1 on `w = nb h q`:
  minion with `last = arrival` (the parent: `q = e(h)`) → enter; minion with `last ≠ arrival` →
  bounce, back on `h` at slot 2; weaker settled or unsettled with a zombie → capture/settle, push
  `w`; stronger → `L` dies; equal-level non-settled agent → `L` rises; alone on an unsettled node
  → `L` waits (wait state: resumes with a settlement when an agent arrives); `Σ sc` rises by 1;
* closure: `sc(root) = deg(root)` would make `Tr` closed under adjacency, so every node would
  hold a settled agent other than `L`: `n ≤ k − 1`, impossible;
* bound: `Σ sc ≤ Σ_{v ∈ Tr} deg v ≤ min(2m, kΔ)` and `≤ k²` (the probed ports of a node lead to
  distinct nodes of `Tr`, `|Tr| ≤ k − 1`); active rounds of `L` at level `i` `≤ 4 (Σ sc + k) + 4`.
Not yet formalised.
* **Done (11 Nov 2026):** `AsvlDFS.lean` part 1 — `Minion`, `Explore`, `explore_amax`,
  `fwd_step` (the forward move at slot 0: the rotor of the minion advances, the leader arrives by
  `rv h q`), `wait_step` (slots 1–3), `no_stronger`, `minion_next` (a minion keeps its rotor unless
  its leader stands on it, or becomes strictly stronger than the leader).  Builds.
* **Done (11 Nov 2026):** `AsvlTree.lean` — the DFS of §9.8 as an **abstract machine** on the port
  graph (no run): state `DSt` (stack, tree, entry port `e`, scan count `cnt`, parent `par`, the
  parent's port `yp`), rotor `rho = (e + cnt) % deg`, invariant `Inv` (stack links: the parent's
  rotor points to the child, the child is open; finished nodes: `cnt = deg` and a probed port of
  the parent; probes lead into the tree), the moves `inc` (bounce / self-loop), `push`, `pop`, with
  `inv_inc`, `inv_push`, `inv_pop`, `back_target`, **`enter_class`** (a probed tree node whose
  rotor is the arrival port is the parent and the scan is complete — no other node can be
  "re-entered"), `self_ok`, **`closure`/`tr_univ`** (a one-node stack with all ports probed
  closes the tree, hence the tree is the whole graph — impossible with `|tr| < n`),
  **`F_le_deg`, `F_le_sq`** (probes `≤ Σ_{tr} deg` and `≤ |tr|²`), `F_inc`, `F_push`, `inv_init`.
  Builds, no `sorry`.
  Next: the simulation of the run by the machine (`AsvlSim.lean`): states `Ex A` (leader on the
  head with `portOf = rho head`) and `Pr A` (leader on the target of the last probe), with S1 tree
  nodes hold a settled agent of strength `≥ σ_L`, S2 the minions of the tree carry the rotor,
  S3 every settled agent of strength `σ_L` is on the tree; then the count of active rounds.

### 9.9 Paper Lemma 5 done (session of 12 Nov 2026, after 7dd35ab6)

* **`AsvlSim.lean` builds** (exit 0, no `sorry`; axioms of `dstate_window`, `dstate_bound`,
  `rise_start`, `z_step`: propext, Classical.choice, Quot.sound).  Contents:
  - per-round facts: `surv_facts(_w)`, `set_pos`, `ges_step`/`gts_step`, `amax_is`,
    **`new_minion`** (a settled agent that takes the leader field `lab L` stood on `L`'s node,
    takes `L`'s port as rotor and `L`'s new level), `last_keep`, `minion_here`, `lead_next`,
    `lead_move_S`, `lead_move_noS`, **`settle_exists`** (the chosen zombie settles),
    `capture_here`, `card_lt` (`|tree| < k`);
  - **`Sim`** (S1–S3) and **`sim_step`** (kept by a round, given the new tree nodes and `L`'s node);
  - states **`Ex`** / **`Pr`** / **`Zs`**, transitions `ex_wait`, `ex_probe` (with `ex_cnt_lt`:
    closure + `|tree| < k ≤ n`), **`pr_step`** (wait alone / self-loop / pop / bounce / capture /
    settle), `z_step`, **`rise_start`** (the rise round starts a level with `init`), `lv_succ_ge`,
    `lab_inv` (a settled agent with leader field `lab L` has level `≤` `L`'s);
  - the potential **`DState L i t v`** (`5 F + phase + 1`), **`dstate_step`** (never drops, `+1` in
    every round with another agent on `L`'s node), **`dstate_window`** (over a window of surviving
    rounds the potential rises by the number of active rounds), **`dstate_bound`**
    (`v ≤ 5 Σ deg + 5`, `≤ 5 k D + 5`, `≤ 5 k² + 5`).
  So: **a leader is active at one level for at most `5 min(Σ deg, kD, k²) + 5` rounds** (paper
  Lemma 5 with an explicit constant; the paper gives none).
* Next (paper Lemmas 6–7): the chase and `L_min`.  Findings while planning (12 Nov 2026):
  - the path of a weak zombie can be re-routed when a node ahead is captured, but **the capturer
    stands on the captured node at that round**, so the distance to the nearest target (leader,
    strong zombie, or agent of virtual level `≥ i + 1`) does not grow by a capture; it grows by at
    most one per 4-round cycle (the target leader's forward probe) while the weak zombie moves
    twice (slots 2–3);
  - the path existence (≤ k steps to a target) needs the tree structure of a level **after its
    leader died or rose** ("frozen trees": the σ-minions' rotors never change again, so `Sim`
    persists without `L`); the head's minion is captured (strength `> σ`) at the round `L` dies or
    rises on it, because a stronger agent on a node is always a leader or covered by one (C2).
* **Done (12 Nov 2026):** `dstate_exists` (every leader has a DFS state at its current level in
  every round: time 0 is the empty state, a rise starts `init`, otherwise `dstate_step`) and
  **`active_bound`** (paper Lemma 5, global: over any window of rounds in which `L` stays a leader
  of level `i`, at most `5 min(Σ deg, kD, k²) + 5` rounds have another agent on `L`'s node).
  Builds.
* `chase2.py` (20 000 + 3 000 runs, a few CPU-seconds): the per-cycle form of paper Lemma 6
  measured **at slot-2 rounds** — a weak zombie of virtual level `i` alone with weak zombies
  (`R_γ`) has its distance `d` to the first route node holding a leader, a strong zombie or an
  agent of level `≥ i + 1` drop by `≥ 1` every 4 rounds — no violation; `R_γ` is rare (≈ 1 % of
  zombie-rounds) and short (`≤ 0.62 k` rounds).  Measured at other slots it can jump: a leader
  probing an ancestor `p` on the route bounces back to its head (distance `pos p` → `pos head`),
  which is why the paper's "every four steps" must be read at slot 2.

#### Plan for paper Lemmas 6–7 (formal), 12 Nov 2026

* **Good_i(t)**: every non-settled agent not alone on its node has virtual level `≥ i` (an agent
  alone on its node is a waiting leader, by C2).  `Good_0` holds; **Good_i is persistent** (by
  `vl_mono`, and a waiting leader does not move, so whatever reaches it had `VL ≥ i`).  Levels are
  `≤ log₂ k` (`two_pow_lv_le`), so `Good_{⌊log₂ k⌋+1}(t)` means every non-settled agent is alone:
  **dispersed**.  Time = `(⌊log₂ k⌋ + 1) · Δ` with `Δ` the length of one step `Good_i → Good_{i+1}`.
* **One step `Good_i(t₀) → Good_{i+1}(t₀ + Δ)`, `Δ = O(B + k)`, `B = 5 min(Σdeg, kD, k²) + 5`:**
  1. *No new level-`i` regime after `t₀`* (a rise to `i` needs an amax leader of level `i − 1`,
     whose VL would be `i − 1`; a waiting leader does not rise).
  2. *Stage 1 (O(k))*: `R_γ` (weak zombies of VL `i` with no leader and no strong zombie on their
     node) empties and is never refilled (a group with a level-`i` leader that dies on a level-`i`
     node is strong; on a higher node its VL rises; cohesion keeps groups together).  Per cycle
     at slot 2: the zombie moves twice (slots 2, 3); leaders move only at slots 0–1 (forward at 0,
     bounce at 1 — from the DFS states); strong zombies only at slot 2; **rotors and captures
     change only on nodes that hold a leader** (targets), so the route prefix before the first
     target is unchanged, and the first target advances by at most one node per cycle.
  3. *Stage 2 (≤ B)*: after stage 1 no waiting leader of level `≤ i` becomes active at level `≤ i`
     (whatever reaches it has VL `≥ i + 1`, or is a level-`i` leader / strong zombie, which makes
     it rise or die); by `active_bound` every active level-`i` leader is done within `B` rounds.
  4. *Stage 3 (O(k))*: with no active level-`i` leader, a strong zombie of level `i` follows its
     route; every rotor change on it is by a leader of level `≥ i + 1`, which leaves a node of
     level `≥ i + 1`; within `4k` rounds its VL rises.
* **Route lemma** (needed by stages 1 and 3): from any settled node, the `last`-route visits
  settled nodes of non-decreasing strength (C1) and reaches a node holding a leader within `< k`
  steps.  Acyclicity inside one strength `σ_M`: live regime → `Sim` (finished → parent, stack →
  toward the head, head → the leader); ended regime → **frozen `Sim`** (the σ_M-minions' rotors
  never change again; the head, or the head's target, is strictly stronger than `σ_M` from the
  round the leader died or rose).  Needs a depth field `dp` in `DSt` (`dp (par v) < dp v`,
  `dp` rising by one along the stack) for the rank `φ`.
* Order: (a) `dp` in `AsvlTree` + rank lemma; (b) frozen `Sim`; (c) route lemma; (d) movement
  facts (leaders move at slots 0–1 only; strong zombies at 2; weak at 2–3; pointer changes only
  under a leader); (e) stages 1–3; (f) `Good_i` assembly; (g) rows.
* **Done (12 Nov 2026), reach invariant**: `DSt.Step`/`DSt.Reach` (every tree node reaches the
  head by the rotors) added to `DSt.Inv` (`reach_inc`, `reach_pop`, `reach_push`, `reach_init`);
  this replaces the depth field of the plan.  `AsvlTree`, `AsvlSim` rebuild.
* **Done (12 Nov 2026), `AsvlRoute.lean`** (builds, no `sorry`, standard axioms):
  `leader_lab`, **`frozen_step`** (after a round that ends the level `i` of `M`, no minion of
  strength `σ` is created or changes its rotor), **`end_cases`/`end_here`/`end_there`** (the node
  where `M` died or rose holds a settled agent strictly stronger than `σ` from the next round on),
  structure **`Tree`** and **`tree_exists`** (every level `(M, i)` has, in every round, its rotor
  structure — live: the DFS state; frozen: the last DFS state with a strictly stronger exit),
  `ptr`/`route`/`HasL`/`SetN`, `route_step` (C1 along a route), **`route_leader`** (paper
  Lemma 6's path: from a node with a settled agent or a leader the `last`-route reaches a node
  holding a leader within `k` steps — pigeonhole, equal strengths on a cycle, the cycle contains
  the head of that level's tree, contradiction with the exit).
  Next: movement facts (leaders move only at slots 0–1, zombies at 2–3), then the chase.
* **Done (12 Nov 2026):** `route_amax` (the route lemma with the target "node with a strongest
  leader", `HasA`, stronger than "a leader": a leader that is not the strongest dies next round),
  `hasA_of_minion`, `route_stepA`.  Builds.

#### Paper Lemma 7, the exact argument to formalise (12 Nov 2026)

Phase `i` starts at `t₀` with `Good_i(t₀)` (persistent).  *Bad* at `t`: non-settled, not alone,
`VL = i` (no agent of level `≥ i + 1` on its node).  A bad agent's node `u` is of one of three
kinds (all levels on `u` are `≤ i`, the strongest is `i`):
* **α**: `u` has a strongest leader `A`; then `A` has level exactly `i` and is active;
* **β1**: no strongest leader, so `u` has a settled agent `s` of level `i` stronger than all, and a
  zombie of level `i` on `u` (a *strong* group: moves at slot 2 only);
* **β2**: as β1 but every non-settled agent on `u` has level `< i` (a *weak* group, moves at slots
  2–3) — the paper's `R_γ`.
Facts: (i) **β2 is never entered after `t₀`** (a group arriving from an α node brings its leader
of level `i`, or of `i + 1`; from a β1 node brings its level-`i` zombie; a waiting leader that gets
company has no settled agent on its node, so V1 gives it a strongest leader); (ii) **a waiting
leader of level `≤ i` never becomes an active leader of level `≤ i` once β2 is empty** (whatever
reaches it comes from an α or β1 node, or has VL `≥ i + 1`: it brings a non-settled agent of
level `i` — the waiting leader rises — or of level `≥ i + 1` — it dies); (iii) **no leader reaches
level `i` after `t₀`** (it would be the strongest of a node of VL `≥ i` with level `i − 1`).
* *Stage 1* (`O(k)`): every β2 agent leaves β2 within `O(k)` rounds — the chase (per cycle, at
  slot-2 rounds, the distance to the first target falls by one).  This is the only part where
  level-`i` leaders move around the zombie; it needs the event analysis of one 4-round cycle
  (leaders move only at slots 0–1: forward at 0, bounce at 1; pointer changes only under a
  strongest leader; a leader that probes a route node and leaves it either bounced — pointer
  unchanged — or left by a forward probe — the pointer leads to it).
* *Stage 2* (`≤ B`, by `active_bound`): after stage 1 an active level-`i` leader stays active and
  of level `i` until it rises, dies or waits for good, so within `5B + 5` rounds no active
  level-`i` leader remains.
* *Stage 3* (`O(k)`): only β1 agents remain bad; every leader now active has level `≥ i + 1`, so
  **every node a leader touches keeps level `≥ i + 1`** and the route prefix ahead of a strong
  zombie only improves: the distance to the first node with a leader or a level-`≥ i + 1` agent
  falls by one per cycle (the strong group moves at slot 2); reaching a waiting level-`i` leader
  makes it rise.
* Then `Good_{i+1}(t₀ + O(B + k))`, and dispersion by `t = (⌊log₂ k⌋ + 1) · O(B + k)`.
* **Done (12 Nov 2026), `AsvlMove.lean`** (builds): `Alone`, `VLge`, `Good`, `alone_leader`
  (alone ⇒ leader, by C2), `alone_stays` (a waiting leader keeps node, mode, level),
  `good_zero`, **`good_step`/`good_mono`** (`Good` persistent), **`good_disp`** (`Good X` with
  `2^X > k` ⇒ dispersed, via `two_pow_lv_le`), **`disp_of_phase`** (a phase bound `Δ` gives
  dispersion from `(Nat.log 2 k + 1) Δ` on).  What remains for the time bound is exactly the
  phase step `Good i t → Good (i+1) (t + Δ)`.
* Refinements found while writing stages 2–3 (12 Nov 2026):
  - the stage-3 hypothesis cannot be "no non-alone leader of level `≤ i`": a strong group reaching
    a waiting level-`i` leader makes it non-alone for one round, then it rises.  The right form
    (**H3**): *every strongest leader of level `≤ i` that is not alone rises in that round*.
    Stage 2 proves H3 from `t₁ + 5B + 6` on: a strongest leader of level `i`, not alone, that does
    not rise survives the round; going back, it was not alone since `t₁` (a wake-up after `t₁`
    brings a non-settled agent of level `i` — from an α or β1 node, by cohesion — or of level
    `≥ i + 1`, and the leader rises or dies), so `active_bound` gives `s − t₁ ≤ 5B + 5`;
  - stage 3 target: `Tgt3 s v` = a settled agent of level `≥ i + 1` on `v`, or a strongest leader
    on `v`.  Under H3 it is **persistent** (a strongest leader on a settled node gives it its new
    level `≥ i + 1`; a waiting one stays; one that settles a zombie gives it level `≥ i + 1`), and
    a route node that is not a target keeps its pointer (no strongest leader ⇒ plain).  A
    leaderless group moves only along its node's pointer and surely at slot 2; so the route
    distance to the first target falls by one per cycle (`route_progress`, a pure route lemma);
  - the same `route_progress` serves stage 1 compared at slot-2 rounds `s` and `s + 4`, with the
    per-cycle facts (pointer of a non-target route node unchanged or the node becomes a target;
    the first target, or the node its pointer then names, is a target four rounds later).
* **Done (12 Nov 2026), `AsvlStage.lean`** (builds): `zombieMove_slot2`, `route_progress` (pure
  route lemma), `set_of_noA`, **`noamax_move`** (a leaderless group moves only along its node's
  pointer, surely at slot 2), **`ptr_keep`** (no strongest leader ⇒ pointer kept), `Tgt3`, `H3`,
  **`tgt3_step`** (stage-3 targets persist under H3), `route_prefix`, `Near`, `near_step`,
  **`chase3`** (under H3, every agent is settled or on a target within `4k + 3` rounds),
  `ok_step`/`ok_mono`, `amax_next_vl`, `after_target`, **`woken`** (a waiting leader that gets
  company does not move that round and is OK the next), `moved_not`, **`stage3_good`** (H3 from
  `t` on ⇒ `Good (i+1)` at `t + 4k + 6`; the delicate case — a leader woken exactly at the final
  round — is handled by tracing the waker, which was OK one round earlier).
  Remaining for the time bound: stage 2 (H3 from "no β2" + `active_bound`) and stage 1 (β2
  empties within `O(k)`), then the phase step and the rows.
* **Done (12 Nov 2026), stage 2 and the assembly** (`AsvlStage.lean`, builds, standard axioms):
  `NoB2`, `Bnd` (`5 min(Σ deg, kD, k²) + 5`), `act_le_Bnd`, `lv_ge_of_amax`, **`wake_rise`** (after
  stage 1, a waiting leader of level `≤ i` that gets company does not stay a leader of level
  `≤ i`), **`stage2`** (`Good i` and no β2 from `t₁` ⇒ H3 from `t₁ + Bnd`), `B2`, `noB2_of`,
  **`b2_back`** (no agent enters `R_γ` while `Good i` holds), **`phase_step`**, **`disp_time`**:
  *given the stage-1 chase bound `W`* (no agent stays in `R_γ` for `W + 1` consecutive rounds of
  a phase), the agents are dispersed from `(⌊log₂ k⌋ + 1)(W + Bnd + 4k + 6)` on.
* **The one remaining gap of the time bound: the stage-1 chase** (`hchase` of `disp_time`, to be
  proved with `W = 4k + O(1)`): per 4-round cycle, compared at slot-2 rounds, with targets
  `Tgt1 v` = a strongest leader, an agent of level `≥ i + 1`, or a non-settled agent of level
  `≥ i` on `v`.  Facts to prove: (P0) strongest-leader groups move only at slots 0 (forward,
  the minion's rotor then names the new node) and 1 (bounce back, rotor unchanged) — from the DFS
  states; (P1) a route node that is not a target at `s` is a target at `s + 4` or has the same
  pointer (its pointer changes only under a strongest leader, which arrives at slot 1 and then
  stays, bounces without changing it, or dies leaving a level-`≥ i` zombie; or arrives at slot 2,
  a target); (P2) the first target `r_d` at `s`, or the node its pointer names at `s + 4`, is a
  target at `s + 4`; (P3) a weak group moves at slots 2 and 3 along pointers.  Then
  `route_progress` with `e = 1` gives `d(s + 4) ≤ d(s) − 1`.

#### A suspected gap in the paper's Lemma 6 (12 Nov 2026) — to settle before formalising stage 1

The paper argues that the sub-path `w′` from a weak zombie `z` to the first leader / strong
zombie / higher agent shrinks by one every four steps because "a leader moves only once or moves
and backtracks in every four steps".  This ignores **absorption**: let `L` (level `i`, chased by
`z`, the first target on `z`'s route at `r_d`) and a stronger level-`i` leader `M` probe the same
node `w` in the same slot-0 round, `w` being a minion of `M` whose rotor is not `M`'s arrival
port.  At slot 1, `M` is the strongest on `w` and bounces back to its head `h′`; `L` dies and
leaves with `M`'s group.  At the next slot-2 round nobody stands on `w`; `z`'s route now runs
`… → r_d → w →` (along `M`'s tree: up to the stack, down to `h′`), so the distance to the first
target can grow by up to `|tree(M)| ≤ k` in one cycle.  The new target is `M` (with the zombie
`L` in its group), which `z` then chases; each absorption needs a strictly stronger level-`i`
leader, so a chase lasts `O(k · #level-i leaders)` by this argument, not `O(k)`.
* `chase2.py`/`chase3.py` (≈ 26 000 random runs, `n ≤ 22`): no per-cycle increase seen, but only
  33 full-cycle checks — `R_γ` agents almost never stay a whole cycle in random runs, so random
  search cannot decide it.  An engineered instance (two level-`i` trees, `L` and `M` probing a
  common node of `M`'s tree in the same slot, a weak group chasing `L`) is the next test.
* Consequence for the rows: the stage-1 chase must either use a potential that charges the jump
  to `M`'s DFS (each absorption costs at most `M`'s remaining tree path, which `M`'s own probes
  pay for), or the phase bound must be weakened; with `O(k)` absorptions per phase the bound
  becomes `O(k²)` per phase, which still meets `base_3`'s `k²` term only, not `min(m, kΔ)`.
  Not resolved; everything else of the time bound is proved (`disp_time` takes the stage-1 chase
  bound `W` as its only hypothesis).

#### The suspected gap is refuted — outcome (c) (12 Nov 2026)

The §9.9 scenario misreads the rule.  When `L` and `M` (same level `i`, `M` stronger) stand on
`w` together, `M` sees a non-settled agent of its own level (`L`), so `newLv M = i + 1`: **`M`
rises, does not move** (its minion of level `i` fails the minion test with the new level, so
`groupMove = none`), and `w`'s settled agent is captured at level `i + 1`.  Checked on the rule
(`sim.rule`, hand-made node: `M` → `L`, level 2, move `None`; minion → level 2; `L` → zombie,
move `None`).  So `w` becomes a level-`(i+1)` target, permanently; no jump.
* **The invariant that forbids the jump** (two parts, both immediate from the rule):
  (J1) *a strongest leader moves only when the settled agent of its node has the leader's new
  strength* (`groupMove` is `some _` only if the minion test passes with `newLv`), so a leader
  that leaves a node leaves a minion of its own new level there, whose rotor (forward, slot 0)
  names the leader's new node, or is unchanged (bounce, slot 1);
  (J2) *two non-settled agents of one level `ℓ` on a node make its strongest leader of level `ℓ`
  rise, and a rising leader does not move*.  Hence **when a leader of level `ℓ` dies or rises on
  `u`, `u` is a level-`ℓ` target in the next round** (a strongest leader, a settled agent of level
  `≥ ℓ + 1`, or the dead leader itself as a non-settled zombie of level `ℓ`; the only way the
  zombie leaves is a slot-2 move along `u`'s pointer, i.e. one route step).
* Data (`search/dispersion-asvl/jump.py`, `deathtgt.py`, 12 000 runs, `n ≤ 24`, ≈ 12 CPU-s):
  **virtual zombies** (every non-target settled node at every slot-2 round, moved along two
  pointers): 118 516 cycles, `d(s+4) − d(s) ≤ −1` in all of them (max −1, never `≥ 0`);
  **level ends**: 43 848 rounds where a leader stopped being a leader of its level, its node was
  a target next round in all; **strongest-leader moves**: 51 462, each left a settled agent of
  the leader's own new level.
* **Stage 1 needs no extra charging**: the potential is the paper's, read at slot-2 rounds:
  `d(s)` = route distance from the zombie's node to the first `Tgt1` node (strongest leader, agent
  of level `≥ i + 1`, or non-settled agent of level `≥ i`); `d(s + 4) ≤ d(s) − 1` while the
  zombie stays in `R_γ`, and `d ≤ k` (`route_amax`), so `W = 4k + 4` in `disp_time`.  Per-cycle
  facts: (P0) strongest-leader groups move only at slots 0–1 (from the DFS states); (P1) a route
  node that is not a target keeps its pointer through the cycle or is a target at `s + 4`
  (pointers change only under a strongest leader; by J1 it either stays, bounces without changing
  it, or forwards and the pointer names its new node, which is then the target); (P2) the first
  target, or the node its pointer names at `s + 4`, is a target at `s + 4` (J1, J2, and slot-2
  moves of strong zombies along the pointer); (P3) a weak group moves at slots 2 and 3 along
  pointers (`noamax_move` + the first clause of `zombieMove` at slot 3).  Then
  `route_progress` (`e = 1`, already proved) gives the step.
* **Lean estimate for stage 1**: ≈ 800–1 200 lines in one new file (J1/J2 as rule lemmas ≈ 150;
  P0 from `dstate_exists` ≈ 150; P1/P2 cycle analysis ≈ 500–700, reusing `lead_next`,
  `capture_here`, `settle_exists`, `ptr_keep`, `noamax_move`; the chase and `hchase` of
  `disp_time` ≈ 150).  Then the stored-ports-below-`n` lemma and `AsvlRows.lean` (≈ 400–600) for
  `base_3` and `base_2`.

### 9.10 Stage 1 in Lean (session of 12 Nov 2026, after the outcome-(c) commit)

* **`AsvlChase.lean` parts 1–2 build** (no `sorry`): `Car`, `Sv`, `T1` (target: settled agent of
  level `≥ i + 1`, or a carrier = non-settled agent of level `≥ i`), `sv_step/mono`, `sig_slot`,
  `amaxX_mode`, `amax_max`, `amax_port`; **J2 = `pair_sv`**; `amax_minion_last` (from the DFS
  states); **J1 split by slot**: `amax_still` (no move at slots 2–3), `amax_fwd` (slot 0: forward
  only, the new rotor names the new node; returns the port), `stay_last` + `stay2` (a leader that
  stayed does not move next outside slot 0), `slot1_last`, `bounce_port`; leaderless groups:
  `car_next_noA`, `noamax_keep`, `noamax_slot2`, `noA_23`; `setN_step`, `ptr_of_last`,
  `amax_car`, `car_step`, `follow1/0/3`; **`lk`** (a route node without a strongest leader at a
  slot-2 round keeps its pointer for the cycle or is a target four rounds later); **`en`** (the
  first target, or the node its pointer then names, is a target four rounds later).
  Next: D1 (`d = 1` impossible in `R_γ`), the prefix walk, the cycle, the chase, `hchase`.
* **STAGE 1 DONE — the time bound is proved (12 Nov 2026).** `AsvlChase.lean` part 3 builds (no
  `sorry`, axioms propext/Classical.choice/Quot.sound): `b2_notT`, `b2_set`, `b2_move` (slots
  2–3), `b2_stay` (slots 0–1), `noA_of`, `walk`, **`cover_amax`** (the strongest leader where a
  route first meets one is a carrier, by C1), **`near_init`** (a target within `k` steps),
  **`cycle`** (with `d = 1` impossible inside), **`chase1`** (`W = 4k + 4`), and
  **`ARun.dispersed`**: on every run with `n ≥ 2`, the agents stand on distinct nodes at every
  round from `(⌊log₂ k⌋ + 1)(8k + Bnd + 10)` on, `Bnd = 5 min(Σ deg, kD, k²) + 5` — paper
  Theorem 1 with explicit constants, no hypothesis left.
  Next: the stored-ports-below-`n` lemma, then `AsvlRows.lean` (`base_3`, `base_2`).
* **ROW `base_3` PROVED (12 Nov 2026)**: `AsvlSolver.lean` (`asvlAlg`, `tEndA`, `regA`,
  `run_final` — dispersed and stable from `tEndA`, `n = 1` trivial — `asvl_timeBound`,
  `reg_size`/`reg_bound`, `asvl_solves`, `asvl_time_le`, `asvl_bits_le`) and `AsvlRows.lean`
  (`mem3`: `⌈log₂(D+1)⌉ + 8 size(k+D+4) + ⌈log₂ k⌉ ≤ 40 log₂(k+D) + 40`; `twoM_le`, `D_pos`;
  `time3`: `tEndA ≤ 82 min(m, min(kD, k²)) log₂ k + 28`;
  **`obligation_Shintaku2020Knowledge_base_3_asvl`**, exactly as generated over `model_base`;
  axioms propext, Classical.choice, Quot.sound).  Booked in `verify/survey/dispersion.md`.
  Next: `base_2` (memory `O(log n)`): the memory part of the light is constant (`(0, 0, none)`)
  and every stored port is `< n` (to prove), so the register is `≤ 8 size(n + 3)` bits.

### 9.11 Rows `base_2`, `base_0`, `directed_0` (12 Nov 2026, after e68e19c1)

* **`AsvlPorts.lean`** (builds): `ruleCore_last_ns`, `ruleCore_port_cases`, `amaxL_single`,
  `settledOf_single`, `ruleCore_alone`; `ARun.deg_le_n`, **`move_valid`** (every move through a
  valid port), **`ports_lt`** (`last`, `port`, `pin < n`, `n ≥ 2`), `reg_size_n`,
  `single_bounded` (a lone agent, any `n`), **`reg_size_all`** (`≤ 8 size(n + 3)` bits).
* **`AsvlRows.lean`** additions: `mem_const` (the memory part of the light is constant, `entry =
  none`), `bits_n` (`≤ 8 size(n + 3)`, no `D`), `memN`, **`obligation_Kshemkalyani2019Fast_base_2_asvl`**,
  `log2_le_self`, **`obligation_Augustine2018Tradeoffs_base_0_asvl`** (k = n domain, time `O(mn)`),
  **`obligation_Italiano2022Directed_directed_0_asvl`** (`model_directed`: bidirected engine
  graphs, same solver).  All axioms propext/Classical.choice/Quot.sound; booked.
* **Rows the Asvl program does not meet as generated** (reasons): `base_4`, `async_1`
  (`O(min(m,kΔ))` with no `log k`), `global_0` (`O(kΔ)`, no log), `base_5`/`rooted_1`
  (`O(k log k log min(k,Δ))`, smaller than `min(m,kΔ,k²) log k` when `m, kΔ ≫ k`), `base_6`,
  `global_1`, `async_2/3`, `rooted_2` (`O(k)`), all `async_*` (asynchronous timing: our proof is
  synchronous), `crash_*` (Asvl is not crash-tolerant), `anonymous_randomized_*` (no labels;
  Asvl needs them), grid/byzantine/silent/dynamic rows (other models or time `O(√n)` etc.),
  `directed_1` (`O(φk²)`, `φ` not a model parameter), `directed_hop_0` (`O(kD)` with `D` the
  diameter: not implied), `more_agents_*` (`k > n`, outside `count = k ≤ n`).
