# The split of the graph-agent engine by assumption — report (13 Nov 2026)

Inventory (written before any change): `inventory.md`.  **Nothing committed.**  Cumulative patch:
`stage-B.patch` (tracked changes but `scratch/READY.txt`, plus the 84 new files of `new-files.txt`).
Steps done: **A** (inventory) and **B** (core, value files, goals, assembler, generic checks, the team
builders).  **Step C not started** (no generated file and no proof file changed), as planned.

## 1. Inventory findings (details: `inventory.md`)
* Engine `Assemble/GraphAgents.lean` (3845 lines) serves **14 families, 72 variant files, 86 model
  declarations**: `assembleT` 23, `assembleTCounted` 18, `assembleTSpace` 2, plain `assemble` 21,
  `assembleKnown` 1; side builders on top of the engine: `GraphAgentsArbitraryLabels` 3,
  `GraphAgentsDelay` 4 + 1, `assembleCap` (`GraphAgentsDynCap`) 3, `DirectedAgents` 2; not on the engine:
  `DynamicRing` (dynamic-exploration `ring`), and the black-hole, broadcast, collision-free, deciding,
  deployment and energy engines.  Reverse closure of the engine: **355 files**.
* **Axes read**: 10 of the 12 model-class axes (communication, timing, ids, faults + budget,
  node-memory, node-ids, topology, initial, direction, count) and 5 family axes (termination,
  knowledge, team, graph-size, start), plus two routing fields (`labelSpace`, `crashes`) and the
  builders' flag `epochs`.  **Recorded but not implemented**: `dynamics` (static system; the dynamic
  builders read it), `algorithm` (read nowhere), orientation, markers, marking, advice, help,
  appearance (only `initial`), connectivity (only `free`).
* **Guards** (old form kept, plain reading as a lemma): communication `= .none`, faults `= .none`,
  node-memory `= .none`, direction `= .undirected`, start `= .simultaneous`, knowledge `= .unknown`,
  termination `= .perpetual`, family `= .blackHoleSearch / .exploration / .rendezvous`.
* **Joint readings**: `ExecOk` (faults × budget × good team × ids × node memory × start × black hole),
  `InstanceOk` (a conjunction of one-axis readings + label space), the task and time (family ×
  timing × ids × `ExecOk` × termination / knowledge / topology through the family's goal), bits
  (knowledge × used memory × registers).
* **The type layer reads no axis** (unlike the plane): instance, program, system, executions,
  outputs are axis-free; the model's `Algo` is a subtype cut out by the communication reading.
* **Register / memory measure** (`RegType`, `regSize = Nat.size ∘ regCode`, `regBits`): the
  axis-free part moved to the core; `usedRegs`, `RegBoundedOn`, `usedMemory`, `registerBits`,
  `instanceBits`, `memoryHorizon`, `coverageMemory` are readings (copied over the parts in `Compose`).
* **Proof side**: 163 Survey proof-side files + 6 `Variants/*`; 145 use `unfold/change/show`, 64 are
  generic in `axes`, 41 use deep positional projections → definitional equality is mandatory.
  Nothing in the engine reads the claims (only the generated `Models/Assumptions/<V>.lean`).

## 2. Design decision
Plane method (definitional equality, old order and nesting, flat `Readings`, guards kept as guards,
interactions as arguments: the faults meaning takes the ids meaning's labels; the goal takes the
termination, knowledge and topology meanings), simplified by the axis-free type layer: **the core
holds the whole type layer and reads no axis** (beyond the assumption strings).

## 3. What was done
* **B1 — core** `Assemble/GraphAgents/Core.lean` (1683 lines): **146 declarations moved verbatim**
  from the engine (`move.py`; full names kept): value types and their atlas instances, ids,
  `LabelSpace`, `GraphAgentAxes`, family/measure/goal records, the assumption strings and
  `axesToAssumptions`, `GraphAgentInstance`, the register (`RegType`, `regCode`, `regSize`, `regOf` + 3
  lemmas, the two `unif_hint`s), `GraphAgentProgram` (+ `Reg`, `Mem`, `regBits`, …, `Silent`),
  `graphAgentSystem`, `computeFixed`, `toAlgorithm`, `trajectory`, outputs, `GraphAgentAlgorithm`,
  `GraphAgentExecution`, `algorithmOutput`, `agentPosition`, `LabelSpaceOk`, `labelCharge'`,
  `compat_undirected`, good team, `GoodDisperses`, `reportedLabel`, the output abbrevs,
  `markedSetOf`, `execDelay` (+1), `bhSchedule`, `EpochsBy` (+1), `instanceSize`, `instanceEdges`,
  `programBits`; and **14 declarations moved verbatim from `GraphAgentsTeam.lean`** (`move_team.py`,
  then folded into the core): `GraphUniformView`, `collapseView`, `GraphUniformProgram` (+ `Mem`,
  `Silent`, `runProgram`, `runAlgorithm`, `eraseView`, `LabelBlind`), `collapseView_forgetOthers`,
  `eraseLabelLight`, `labelCharge` (+2).  **8 goal reads moved verbatim** into the goal files
  (`bfsAgentsRead`, `collaborativeExplorationRead`, `decontaminationState`, `leaderElectionAgentsRead`,
  `mdsAgentsRead`, `misAgentsRead`, `mstAgentsRead`, `treasureHuntRead`).  `-- assembles:`/`-- atlas:`
  tags stay in the engine (the site counts them there).  The engine (now 2243 lines) imports the core
  and the 8 goal files; the reads of axes (`initialConf`, `ExecOk`, `InstanceOk`, `graphTask`, …,
  `assemble`, `assembleKnown`) stay there as the old readings.
* **B2 — assumption files** (`write_assumptions.py`, `write_goals.py`): 15 axis files (`Meaning`) and
  **49 value files**, 1 goal-meaning file and **15 family goal files**; table
  `scripts/graphagent_assumption_files.json`; `value-table.md`.
* **B3 — assembler** `Compose.lean` (366 lines): `Parts` (15 meanings + goal), `Readings`, `modelOf`
  (matches on no value), `leastTime`, the old definitions copied over the parts (`initialConf`,
  `execOk`, `instanceOk`, `schedule`, `coverage`, `memoryHorizon`, `usedRegs`, `RegBoundedOn`,
  `graphTask`, `bhTask`, `holdsAt`, `read`, `TimeBound`, `BHTimeBound`, `EpochTimeBound`, `usedMemory`,
  `registerBits`, `instanceBits`), `Parts.readings`, `compose`; **the team builders**: `runProgram_silent`,
  `modelOfU`, `Parts.uniformAdmissible`, `composeU`, `composeT` (the `bound-n` branch selected by the
  knowledge meaning's `knowsBound`), `composeTCounted`, `composeTSpace`.  Routing fields read as they are
  (`axes.crashes`, `axes.labelSpace`).
* **Checks** `SplitCheck.lean` (716 lines, root only): `<axis>Of`, `goalOf`, `partsOf`, `partsOf_*`;
  **every value's meaning = the old reading** (`communicationOf_isNone`, `timingOf_predicate`,
  `idsOf_admits`, `idsOf_visible`, `faultsOf_isNone`, `nodeMemoryOf_isNone`, `nodeIdsOf_ok`,
  `topologyOf_ok/connected/bipartite`, `initialOf_ok`, `directionOf_isUndirected`, `countOf_ok`,
  `terminationOf_isPerpetual/goal`, `knowledgeOf_isUnknown/knowsBound`, `teamOf_ok`, `graphSizeOf_ok`,
  `startOf_isSimultaneous`, `goalOf_*`; by `cases` + `rfl`); one equality per old definition
  (`initialConf_eq`, `execOk_eq`, `instanceOk_eq`, `schedule_eq`, `coverage_eq`, `memoryHorizon_eq`,
  `usedRegs_eq`, `regBoundedOn_eq`, `graphTask_eq`, `bhTask_eq`, `holdsAt_eq`, `read_eq`,
  `timeBound_eq`, `bhTimeBound_eq`, `epochTimeBound_eq`, `usedMemory_eq`, `registerBits_eq`,
  `instanceBits_eq`); **`assemble_eq_modelOf` (by `rfl`)**; `task_eq`, `time_eq`, `timeBounded_eq`,
  `readings_eq`; **`assemble_eq_compose` for every axes record, goal and `epochs`**;
  **`assembleUniform_eq_modelOfU` (by `rfl`)**, `modelOfU_congr`, `bound_congr`, `counted_congr`;
  **`assembleUniform_eq_composeU`, `assembleT_eq_composeT`, `assembleTCounted_eq_composeTCounted`,
  `assembleTSpace_eq_composeTSpace`, each for every axes, goal and `epochs`**; four closed examples
  **by `rfl`** (`assemble` dispersion, `assemble … true` exploration, `assembleTCounted` dispersion,
  `assembleT … true` dispersion) — the form Step C's generated models will use.
* Builders **done**: `assemble`, `assembleUniform`, `assembleT`, `assembleTCounted`, `assembleTSpace`
  (64 of the 86 models).  **Not done** (they keep their readings on top of the engine):
  `assembleKnown` (1), `GraphAgentsArbitraryLabels.assemble` (3), `GraphAgentsDelay.assemble/Anon` (5),
  `assembleCap` (3), `DirectedAgents.assemble` (2).

## 4. Axis/value → file (`value-table.md`; root `Assemble/GraphAgents/Assumptions/`)
`Model/Communication/{None,Local,HHop,Global}`, `Model/Timing/{Sync,Async}`,
`Model/Ids/{Anonymous,Homonymous,Unique}`, `Model/Faults/{None,Crash,WeakByzantine,StrongByzantine}`,
`Model/NodeMemory/{None,Whiteboard}`, `Model/NodeIds/{Anonymous,Labelled}`,
`Model/Topology/{Arbitrary,Ring,Tree,Grid,Complete,Hypercube,Bipartite}` (the graph classes),
`Model/Initial/{Arbitrary,Rooted,Dispersed}`, `Model/Direction/{Directed,Undirected}`,
`Model/Count/{Any,KLeN}`; `Family/Termination/{Return,Stop,Perpetual}`,
`Family/Knowledge/{None,BoundN,Map,Sod,NDelta,Unknown,Known}`, `Family/Team/{Any,KEqN,Large}`,
`Family/GraphSize/{Countable,LocallyFinite,Finite}`, `Family/Start/{Delay,Simultaneous}`; goals
`Family/Goal.lean` and `Family/<Family>/Goal.lean` for the 15 families (Dispersion, Exploration,
BlackHoleSearch, Rendezvous, BfsAgents, CollaborativeExploration, Decontamination, DynamicExploration,
GatheringGraphs, LeaderElectionAgents, MdsAgents, MisAgents, MstAgents, SubgraphCountingAgents,
TreasureHunt).  No files for the unread axes (dynamics, algorithm, orientation, markers, marking,
advice, help, appearance, connectivity).

## 5. Converted, decoupled, left
**Converted: 0 models** (Step C not started); 64 of the 86 are equal to `compose*` at their parts *as
theorems* (generic `assemble_eq_compose`, `assembleT_eq_composeT`, `assembleTCounted_eq_…`,
`assembleTSpace_eq_…`).  **Decoupled: none** (the side builders sit on the engine's readings; they
need composing, not decoupling).  **Left**: all 72 model files, all proof files.
**Edits to proof files: none.**  Changed statements: none (moves are verbatim with full names; the
engine's remaining definitions are unchanged).

## 6. Measurements (`measure.py` → `before.json`, `after-B.json`; new/changed files re-timed, 1 thread, `times.tsv`)
| set | before (A) | after B |
|---|---|---|
| model files with the old engine in closure | 72 / 72 | 72 / 72 (Step C not done) |
| 72 model closures, median files / lines / net CPU | 48 / 22 380 / 1.23 | 61 / 23 022 (+3 %) / 1.17 |
| 110 proof files with the old engine | 110 | 110 |
| proof closures, median | 68 / 26 002 / 1.49 | 81 / 26 642 (+2 %) / 1.44 |
| **rebuilt when one meaning changes** (files / CPU-min) | | |
| timing `sync`, faults `crash`, topology `ring`, goal dispersion, `Compose` | — | 4 / 0.2–0.3 each (value file, `SplitCheck`, root, `Representatives`; nothing reads them yet) |
| axis file `Faults` | — | 9 / 0.3 |
| core | — | 438 / 16.9 |
| old engine `GraphAgents.lean` | 355 / 16.6 | 356 / 16.6 |
| `GraphAgentsTeam.lean` | 235 / 11.2 | 236 / 11.2 |
(Raw file counts rise — one file per value; the moved code is the same, +≈640 lines of headers, docs
and the copied readings in the closures.)  `check_closure --summary` (library = one file): every
graph-agent family +1 (e.g. Dispersion median 56 → 57, Exploration 52 → 53, Rendezvous 62 → 63,
CollaborativeExploration 66 → 67); all 756 files, median 46 (unchanged).  `coupling_report --variants`
closure files (median): BfsAgents 51 → 64, Collaborative 85 → 98, Dispersion 219 → 232, Exploration
77 → 90, GatheringGraphs 90 → 103, Rendezvous 111.5 → 124.5 (CPU unchanged; raw files).
**Allowlist 204 → 208**: 92 entries raised by +1 and 4 added at 61 (`Dispersion/AsvlCohesion`,
`Dispersion/CapTimeLower`, `Exploration/KnownSize`, `Exploration/TreePolylog/Engine`), the cause
written in each line (the graph-agent assumption library enters the closure through
`Assemble/GraphAgents.lean`).  First attempt had +2 for the team users because the uniform programs
were in a separate file outside the counted library; folded into the core (axis-free type layer).

## 7. What still imports the old engine
Everything that did (72 model files, 14 umbrellas, the `Common` files, 163 proof-side files, the
side builders), plus `SplitCheck.lean` (root only).  The core, `Compose.lean` and the 80 assumption
files do not.

## 8. Checks (after the last change, foreground)
| check | result |
|---|---|
| `LEAN_NUM_THREADS=3 lake build MobilityMatters` | OK, 11 703 jobs (`build-B2.log`) |
| `audit_axioms` | **66 806** theorems, 0 non-standard (HEAD 66 588, **+218** = 223 in the new modules (100 written theorems, 54 automatic `mk.injEq`/`mk.inj`/`mk.sizeOf_spec` of the 18 new structures, 53 equation lemmas realised by `unfold`/`simp` in `SplitCheck`, 6 abstracted proofs, 10 other auxiliary) − 5 lazily realised lemmas no longer generated elsewhere; `thm-B.txt`) |
| `compare_claims --rev e87ac5cd` | 1876 IDENTICAL but the 2 listed exceptions |
| `compare_models` | exit 0, IDENTICAL but the 171 converted earlier and the 1 listed exception (no graph-agent model changed) |
| `check_reachable` | 5 problems, all **foreign untracked**: `Dispersion/DirectedBFS`, `Exploration/DiksLower{,/Abstract,/Bridge}`, `ExplorationLuminous/DattaLower` |
| `gen.py models --check` | every generated file is up to date |
| `scripts/test_*.py` | bounds, sector, linked_source_drift OK; **ownership OK (no record needed a refresh)**; reachability fails only on the 5 foreign files |
| `site/test_progress_snapshot.py` | OK (36) |
| headline | **477 of 1461** (progress page built into the scratchpad) |
| `site/build_results.py` (output to the scratchpad) | every named declaration of `results_src/rendezvous-labelled-trees.md` found (it names `minLabel`, `needsOmegaTimeT_D`, the TreeUpper/TreeLabelLower/TreeDistanceLower theorems — none moved); only "broken links" from the redirected folder; no site file written |
| `check_closure.py` | exit 0, 756 files, 208 allow-listed |
| sorry / native_decide / axiom in added text | none |
| foreign files (read-only compile) | `DiksLower/Abstract`, `Dispersion/DirectedBFS` compile; `DiksLower/Bridge` has 16 errors in list lemmas (`mv_colour_inj`, …) unrelated to the engine — a student's work in progress (edited 20:35), not touched |

## 9. Plan and estimate for the rest of the class
1. **Step C, the generator** (≈ 1 session): `GRAPH_AGENT_SPLIT` for the 64 models of `assemble`,
   `assembleT`, `assembleTCounted`, `assembleTSpace` — `parts_<v>` (15 value files + goal file),
   `model_<v> := Compose.compose*/composeT* axes_<v> familyGoal [true] parts_<v>`; generated
   `SplitCheckVariants.lean` with `model_<v> = <old builder> … := rfl` (the four closed `rfl`
   examples of `SplitCheck` show it holds); `compare_models.py` to accept exactly these.  The
   `model_<v>_teamAt` proofs use `assembleT_teamAt`/`assembleTCounted_teamAt`: restate over
   `composeT`/`modelOfU` (or keep, via the equality).  Proof files: imports of the old engine where
   they reached it through the models (`need_import.py`); `axes` named where an old lemma inferred it.
2. **Side builders** (≈ ½–1 session): `assembleKnown` (`withBound` over `compose`, guard `boundN`),
   `GraphAgentsArbitraryLabels`/`GraphAgentsDelay` (their own `InstanceOk`/`taskD` over the parts),
   `assembleCap` and `DirectedAgents` (own systems: compose only their readings of the axes).
3. **Restating the proofs over the parts** (3–5 sessions): 145 proof files unfold the old readings;
   dispersion (101 files) and exploration (63) by cluster; method as in patrolling (properties of
   meanings, old forms derived in a per-family `Engine.lean`).  The guards become plain afterwards.
