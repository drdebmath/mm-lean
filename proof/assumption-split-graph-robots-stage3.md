# The split of the graph-robot engine by assumption, stage 3: the single-family engines — report (13 Nov 2026)

Stage 3 applies the design of the pilot (`ownscratch/assumption-split/design.md`) and of stage 2
(`proof/assumption-split-graph-robots.md`) to the 30 variants of `exploration-luminous` (EL) and
`oblivious-exploration` (OE) that were still on single-family engines.  The inventory, written
before any change, is `inventory.md` (this folder).  **Nothing committed.**  The working tree is
`stage-final.patch` (`save_patch.sh`: tracked changes but `scratch/READY.txt`, plus the 14 new
files of `new-files.txt`).

## 1. Summary

* **Main finding of the inventory.**  Of the "single-family engines", only `GridEgo` (10 EL grid
  variants) and `ObliviousGridFull` (OE `grid`) are built on the graph-robot engine.  The paper
  engines `LuminousRing*`, `LuminousGrid*`, `LuminousTorus*` (19 variants) never imported it; their
  model files did, through the generator: the umbrella `Assemble.GraphRobots` (for
  `GraphRobotAxes`, which is in `Core`) and `Assemble.GridEgo`, the latter by a **generator bug**
  (`split_family_models` cut the namespace `GFrame` to the empty string, so the test "the code names
  this namespace" matched any dot, and every EL model imported `GridEgo`).
* **Converted** (each model composed from its own assumption files, each with its equality theorem,
  proved, not `rfl`): `ObliviousGridFull` → topology `GridWholeView` (OE `grid`); `GridEgo` →
  topology `GridEgo` (EL `grid_fsync_perpetual`, `grid_fsync_stop_chirality_phi2`,
  `grid_async_{stop, stop_phi2, stop_chirality, stop_chirality_phi2, perpetual_phi2,
  perpetual_phi3, perpetual_chirality, perpetual_chirality_phi2}`).  19 converted variants in all
  (8 of stages 1–2 + 11).
* **Decoupled, not split** (rule 5): the 19 variants on the paper engines.  Their model files now
  import `GraphRobots.Core` and the paper engine only; the model declarations are unchanged.
  Splitting the papers' models into the graph-robot assumption files would replace the papers'
  semantics (rule tables on the papers' views over `ZMod n` / `ℤ × ℤ`, the papers' FSYNC/ASYNC
  executions and crashes) by the engine's, i.e. change what the models mean — exactly what the
  triage of 24 Oct moved these variants away from.
* **Not converted:** `RingDeploymentTeam` (family `ring-deployment`, not EL/OE: the circle model
  of `Circle.lean`, a plane-robot class with plane axes); see §8.
* **`Survey/ExplorationLuminous/Proofs.lean` split** into 9 files, verbatim, same namespace; it is
  an umbrella; `GridAll` and `ObliviousFsyncObstruction` import only the pieces they use.
* **The two weakened helper lemmas are repaired** (§4) and their old statements derived in Lean.
* **Effect.**  Model files of the 38 variants whose closure has the old engine: **30 → 0**; proof
  files: **49 → 1** (`Proofs/Engine.lean`, which states facts about the old engine itself).  A
  change of an old engine part rebuilds **≈20 files (1.6 CPU-min) instead of ≈131 (13.2)**.
* **All checks pass** (§9): build 11446 jobs; 65687 theorems, 0 non-standard axioms (+60, every one
  accounted for); claims IDENTICAL; models identical but the 19 converted, each with its equality;
  reachability 0; generated files up to date; all `scripts/test_*.py` (ownership after a reviewed
  pin move); site test; headline 477 of 1461; closure check exit 0 (allowlist 228 → 189).

## 2. Engines: converted and not

| engine | variants | decision | why |
|---|---|---|---|
| `ObliviousGridFull` | OE `grid` | **converted** → `Topology/GridWholeView.lean` | the old engine's `gridModel` with the view range `a + b`; meanings read: scheduler, memory, chirality, exclusivity, faults, crashes, start, goal (visibility not read, as before) |
| `GridEgo` | 10 EL grid variants | **converted** → `Topology/GridEgo.lean` | reads scheduler, memory, visibility, chirality, exclusivity, faults, crashes, start (incl. the designated lights), goal; plus the generator's reviewed `perRobotLights` (an assembler argument, not an assumption) |
| `LuminousRing`, `LuminousRingAsync`, `LuminousRingCrash`, `LuminousRingPhi2`, `LuminousGrid`, `LuminousGridVariants`, `LuminousGridPerpetual`, `LuminousTorus`, `LuminousTorusPhi1` | 19 EL variants | **decoupled** (model file imports `Core` + the paper engine), **not split** | paper models; splitting them changes their meaning (rule 5) |
| `RingDeploymentTeam` | `ring-deployment` (2 files) | **left** | another family and model class (the circle; plane axes); out of the 38 |

The old single-family assemblers `Assemble/GridEgo.lean` and `Assemble/ObliviousGridFull.lean` stay
as the **references** of the equality theorems (imported only by `SplitCheck.lean` and the root);
their axis-free parts moved verbatim into topology base files.

## 3. The new assumption files and the axis/value → file table

New files (14): `Assumptions/Model/Topology/Grid/Base.lean` (grid instances, programs, algorithms,
system, executions; moved verbatim from `GraphRobots/Grid.lean`), `Topology/GridWholeView/Base.lean`
(the full view; moved verbatim from `ObliviousGridFull.lean`), `Topology/GridWholeView.lean` (the
assembler), `Topology/GridEgo/Base.lean` (frames, egocentric view and system, programs; moved
verbatim from `GridEgo.lean`), `Topology/GridEgo.lean` (the assembler), and the 9
`Survey/ExplorationLuminous/Proofs/*.lean`.

Changed assumption files: `Engine/Start.lean` gains the field `designatedLights : Bool` (whether the
robots start with their designated lights; `Designated` true, `TowerFree`/`Arbitrary` false) —
the old egocentric engine read the start *value* there; `Engine/Exclusivity.lean` gains
`Meaning.AdmitsSolo`, `Model/Faults.lean` gains `Meaning.AdmitsFaultFree`, each value file one
lemma (§4).  No new axis or value: the grid variants use the existing value files.

`scripts/graphrobot_assumption_files.json` (topology entries; the value table is unchanged):

| family : topology | topology file | slots | old model (reference) | equality |
|---|---|---|---|---|
| EL `.ring` | `Topology/Ring` | sched, memory, visibility, chirality, exclusivity, faults, crashes, start, goal | `assemble` | `assemble_eq_ring` |
| EL `.triangular` | `Topology/Triangular` | … + frameConsistency | `assemble` | `assemble_eq_triangular` |
| OE `.ring` | `Topology/RingWholeView` | sched, chirality, exclusivity, faults, crashes, start, multiplicity, goal | `assemble` | `assemble_eq_ringWholeView` |
| **OE `.grid`** (new) | `Topology/GridWholeView` | sched, memory, chirality, exclusivity, faults, crashes, start, goal | `Assemble.ObliviousGridFull.assemble` | `assemble_eq_gridWholeView` (`cases kind <;> rfl`) |
| **EL `.grid`** (new) | `Topology/GridEgo` | sched, memory, visibility, chirality, exclusivity, faults, crashes, start, goal (+ `perRobotLights`) | `Assemble.GridEgo.assemble … per` | `assemble_eq_gridEgo` (propext on the admissibility, `gridEgo_admissible_iff`; tasks by `gridEgo_task_eq`) |

Value → file: as in stage 2 (33 values; `scheduler async/ssync/fsync/sequential` →
`Family/Scheduler/*`, `memory none/own/others/both` → `Family/Memory/{Oblivious,FSta,FCom,Lights}`,
`visibility phi1–3`, `chirality none/common`, `exclusivity towers/exclusive`, `faults
none/crash/weakByzantine/strongByzantine`, `start designated/towerFree/arbitrary`, `multiplicity
none/weak/strong`, `frameConsistency perRound/perRobot`, `goal EL terminating/perpetual/both`,
`goal OE terminating/exclusivePerpetual/both`).  New `not_read` notes: visibility and multiplicity
on the papers' grid, multiplicity on the egocentric grid.

Generator (`scripts/generate_models.py`): the `GFrame` bug fixed (`short_ns`);
`PAPER_ENGINE_VARIANTS` (model files import `Core`, not the umbrella); 11 variants added to
`GRAPHROBOT_SPLIT_VARIANTS`; topology keys `split_check_old` (the old model) and `extra_args`
(`perRobotLights` from `GRID_EGO_VARIANTS`); the reviewed `GRID_EGO_VARIANTS` provenance comment
kept in the converted model files; family umbrellas of EL and OE import `Core` instead of the old
engine.  `scripts/compare_models.py` accepts an equality with the topology's old model.

## 4. The repair of the two helper lemmas

* `TriangularOneRobot.not_task_one`: `hex : P.exclusivity = Towers.meaning` → **`hex :
  P.exclusivity.AdmitsSolo`** ("the exclusivity allows the runs of at most one robot"; both values
  have it: `Towers.admitsSolo`, `Exclusive.admitsSolo`).  The exclusive case is back.
* `Bridge.explorable_of_task`: `hfaults : P.faults = None.meaning` → **`hfaults :
  P.faults.AdmitsFaultFree`** ("a fault-free execution meets the four clauses"; all four values
  have it: `{None,Crash,WeakByzantine,StrongByzantine}.admitsFaultFree`, from
  `Execution.faultsOk`).  Every faults value is back.
* The **old statements, verbatim over the old engine and any `axes`**, are derived in
  `Assemble/GraphRobots/SplitCheckProofs.lean`: `old_not_task_one`, `old_explorable_of_task`.
  The same device keeps the new GridEgo lemma `GridOneRobot.not_explores_one/not_task_one` at its
  old generality (any exclusivity; `old_grid_not_explores_one`, `old_grid_not_task_one`).
* Callers: `TriangularConsistent`, `TriangularLights`, `TriangularOneRobot` (rows unchanged; they
  pass `Towers.admitsSolo`), `Bridge.explorable_of_task_ring(_ssync)` (pass `None.admitsFaultFree`).

## 5. Every changed public statement (old → new); audit `statement-audit.txt` (`decls.py`)

Hand-written files changed or new (49): **0 removed, 99 moved verbatim, 48 added, 26 changed.
No row theorem changed** (none of `obligation_*`, `lb_*`, `optimal_*`, `open_*`, `Das2025*`,
`Nagahama2022*`, … is among the 26); `compare_claims` IDENTICAL; no tracker touched.

| declaration | old | new | reason / old form recovered by |
|---|---|---|---|
| `TriangularOneRobot.not_task_one` | `hex : P.exclusivity = Towers.meaning` | `hex : P.exclusivity.AdmitsSolo` | repair (§4); `old_not_task_one` |
| `Bridge.explorable_of_task` | `hfaults : P.faults = None.meaning` | `hfaults : P.faults.AdmitsFaultFree` | repair (§4); `old_explorable_of_task` |
| `Engine.Start.Meaning` (+ the 3 value `meaning`s, `SplitCheck.startOf`) | 3 fields | + `designatedLights : Bool` | the egocentric start reads the value; `start_*` theorems still `rfl` |
| `GridOneRobot.not_explores_one`, `not_task_one` | any `axes` with start/faults/scheduler values, over `egoEnv`/`egoTask` | any `P : GridEgo.Parts` with the same values as meanings, `hex : AdmitsSolo` (+ `hgl` for the goal the old one fixed) | restated over the parts; `old_grid_not_explores_one`, `old_grid_not_task_one` |
| `GridNagahama.n_solves`, `Three.t_solves`, `GridRauch.rauch_solves`, `GridTwoOneColour.not_task_two` | `egoTask Models.axes_<v> .explorationLuminous .<kind> alg w` | `GridEgo.task Models.parts_<v> alg w` | restated; `old_n_solves`, `old_t_solves`, `old_rauch_solves`, `old_not_task_two` |
| `GridNagahama.nAlg_admissible`, `Three.tAlg_admissible`, `GridRauch.alg_admissible` | `alg.Admissible Models.axes_<v> true` | `GridEgo.Admissible Models.parts_<v> true alg` | restated; `old_nAlg_admissible`, `old_tAlg_admissible`, `old_rauch_alg_admissible` |
| `GridNagahama.start_corr`, `Three.start_corr3`, `GridRauch.start_ms`; defs `GridOneRobot.bounce`, `GridTwoOneColour.runC` (bodies) | `p.startConfig .designated w φ` | `GridEgo.startConfig Designated.meaning p w φ` | definitionally equal; `old_start_corr`, `old_start_corr3`, `old_start_ms` (by the new proof term) |
| `GridTwoByTwo.sound`, `program_fails` | `¬ fullTask Models.axes_grid .obliviousExploration .terminating ⟨1,1,P⟩ twoWorld` | `¬ GridWholeView.task Models.parts_grid ⟨1,1,P⟩ twoWorld` | restated; `old_sound`, `old_program_fails` |
| `GeneratedGrid.holdsRun_async_of_fair` | `Scheduler.holdsRun .async e.toRelaxed` | `e.sched.Fair ∧ (NoFaults e.toRelaxed → Async.IsFairTrace alg e.conf)` | its unfolding (so the file needs no old engine; stays universe-polymorphic); `old_holdsRun_async_of_fair` |
| defs `GeneratedGrid.idleOne`, `GridFull.chainAlgo` (bodies) | `⟨fun _ => ⟨rfl, rfl⟩, fun _ => le_rfl, rfl⟩` | `⟨rfl, rfl⟩` | the admissibility of the composed model (`Oblivious.meaning`) |

Proof bodies only: `Proofs/RingObliviousAsyncStop.not_degenerate` (`⟨rfl, rfl⟩` and
`parts_….visibility.range` instead of the old `Admissible` and `Visibility.range`),
`GridNagahamaRun/Three`, `GridRauch`, `GridTwoOneColourRun`, `GridFull`, `GeneratedGrid`,
`GridTwoByTwo` (`henv.2.2.1 rfl` → `henv.2.2.1`, environment tuples, `hA.1 rfl` → `hA`).  Imports
only: `GridAll`, `ObliviousFsyncObstruction`, `GridNagahama`, `GridRauchRules` (from every engine to
`Topology/GridEgo/Base`).  Proof-text change (`git diff --numstat`, + / −): GridOneRobot 44/28,
TriangularOneRobot 14/9, Bridge 14/9, GridTwoByTwo 9/7, GridNagahamaRun 8/6, GridNagahamaThree 8/6,
GeneratedGrid 8/7, GridRauch 7/5, GridTwoOneColourRun 7/9, TriangularConsistent 3/2,
TriangularLights 3/2, GridFull 2/2, imports-only 4 files.

**Added (48)**, among them the 17 `old_*` derivations and 5 `SplitCheck` theorems
(`assemble_eq_gridWholeView`, `assemble_eq_gridEgo`, `gridEgo_startConfig_eq`,
`gridEgo_admissible_iff`, `gridEgo_task_eq`), defs `gridWholeViewParts`, `gridEgoParts`,
`gridEgoModelOf`, `startLightsOf`, the two topology assemblers (`Parts`, `env`, `task`, `assemble`,
`Admissible`, `startConfig`, 4 theorems), `AdmitsSolo`, `AdmitsFaultFree` (+6 value lemmas).
Generated: 11 `parts_<v>` and in `SplitCheckVariants.lean` 11 `parts_<v>_eq` + 11
`model_<v>_eq_assemble`.

**Theorem count 65627 → 65687 (+60), exactly:** 6 value lemmas, 4 in `Topology/GridEgo` (3
structure auto-lemmas of `Parts` + `assemble_assumptions`), 6 in `Topology/GridWholeView` (3 + 3), 5
in `SplitCheck`, 17 in `SplitCheckProofs`, 22 generated (`thm-mods.txt`; moved theorems keep their
names).

## 6. Measurements (`measure3.py`; CPU from `ownscratch/bench/times.tsv`, the two earlier stages' and this folder's `times.tsv` — the 79 new/changed files re-timed, one thread; full tables `compare.md`)

**Closures** (files / lines / CPU-min (net)):

| set | before | after |
|---|---|---|
| 38 model files: with the old engine | 30 | **0** (2 ring-deployment files keep it; outside the 38) |
| 38 model files: median | 55 files / 17222 lines / net 1.21 | **50 / 13216 / 1.08** |
| proof files of the 38 (75 → 79): with the old engine | 49 | **1** (`Proofs/Engine`) + ring-deployment `Proofs` |
| proof files: median | 72 files / 21677 lines / net 2.01 | **55 / 15582 / 1.55** |
| proof files: sum of net CPU of closures | 256.0 min | **204.7 min** |

| file | before | after |
|---|---|---|
| model `RingFsyncPerpetual` (paper engine) | 64 / 21196 / 5.6 (1.67) | 38 / 13290 / 3.5 (1.15) |
| model `TorusFsyncPerpetualPhi2` (paper engine) | 58 / 17650 / 4.8 (1.25) | 32 / 9744 / 2.6 (0.73) |
| model `GridFsyncStopChiralityPhi2` (GridEgo) | 55 / 17221 / 4.6 (1.21) | 51 / 11977 / 4.2 (1.02) |
| model OE `Grid` | 55 / 17062 / 4.5 (1.19) | 51 / 13094 / 4.2 (1.06) |
| EL `GridRauch` | 88 / 32711 / 14.6 (9.25) | 59 / 13922 / 5.1 (1.48) |
| EL `GeneratedRing` | 73 / 22500 / 6.3 (1.84) | 47 / 14593 / 4.2 (1.31) |
| EL `OneColourGeneral` | 85 / 26541 / 7.5 (2.31) | 59 / 18632 / 5.4 (1.78) |
| EL `GridOneRobot` | 60 / 19361 / 5.7 (2.10) | 56 / 14135 / 5.3 (1.91) |
| EL `GridAll` | 117 / 35412 / 22.8 (15.54) | 11 files (`check_closure`) |
| EL `Proofs` (umbrella) | 115 / 34686 / 22.5 (15.37) | 109 / 31215 / 21.9 (15.21) |
| EL `Proofs/RingObliviousAsyncStop` (new) | — | 54 / 13866 / 4.4 (1.08) |
| OE `GridTwoByTwo` | 60 / 18555 / 4.9 (1.34) | 56 / 14590 / 4.6 (1.20) |

**Files rebuilt when one meaning changes** (files / CPU-min):

| change | before | after |
|---|---|---|
| old engine umbrella / `Axes` / `Ring` / `Triangular` / `Grid` / `Torus` / `Circle` | 130 / 136 / 131 ×5 (13.1–13.6 min) | **19 / 25 / 20 ×5 (1.5–2.0 min)** |
| engine `GridEgo` (now the reference) | 109 / 11.4 | **6 / 0.5** |
| engine `ObliviousGridFull` (now the reference) | 9 / 0.7 | 6 / 0.5 |
| engines `LuminousRing` / `LuminousGrid` / `LuminousTorus` | 48 / 76 / 45 | 42 / 70 / 39 |
| core (`Core.lean`) | 268 / 25.8 | 278 / 26.6 |
| scheduler `async` / `fsync` | 42 / 16 | 65 / 26 |
| visibility `phi-2` | 16 / 2.9 | 31 / 4.4 |
| chirality `common` | 14 | 29 |
| memory `lights` | 20 | 48 |
| faults `none` / `crash` | 72 / 11 | 105 / 11 |
| axis `Engine/Start` / `Model/Faults` (new measurement) | — | 117 / 132 |
| topology grid (base) / grid ego / grid whole view (new) | — | 66 / 35 / 12 |
| topology triangular / ring / ring whole view | 16 / 16 / 57 | 16 / 17 / 57 |
| multiplicity `strong` | 34 | 34 |

The value files' counts go **up** (the grid variants and their proofs now depend on their own
value files instead of the whole old engine) — the expected direction, as in stage 2.  The core
still sits under every model of the class (+10: the new topology and proof files); see stage 2,
§5, for how to reduce it (split `Core` per axis; give variants their survey ids directly).

**Coupling** (`coupling_report.py --variants`): EL statement change 10.5/26 → 10.5/25, model change
8.0/22 → 8.0/21, **closure median 82.0 files / 4.6 min → 59.0 / 3.6**; OE unchanged (127.5 / 7.7);
all 334 variants closure median 66.5 → 60.5.  **`check_closure.py --summary`**: EL 71 → 80 files,
median **62 → 41**, p90 77 → 51, max 94 → 86; OE median 39.5 → 37.5.

**Allowlist** (`allowlist-changes.txt`): 39 entries removed (now within the budget of 60: all EL
files, e.g. `GridRauchRules` 73 → 14, `GridAll` 94 → 11, `ObliviousFsyncObstruction` 93 → 36,
`GeneratedTorusPhi1` 73 → 54), 2 lowered (`GridTwoChiralityRows` 80 → 61, `Proofs` 92 → 86); none
raised; 228 → 189 entries.

## 7. Ownership review

`test_ownership_obligation_links.py` failed with 4 stale records, all through
`Survey/ExplorationLuminous/Proofs.lean` (pins equal HEAD's blob, so the staleness is this task's):
`ring-crash-perpetual-oblivious-fsync-obstruction`, `grid-three-two-colours-bounded-formal-model`,
`ring-crash-terminating-fixed-pattern-obstruction`, `ring-myopic-three-ssync-obstruction`.  Their
owned declarations in that file (`ring_crash_library_content`, `ring_crash_terminating_library_content`,
`ring_oblivious_library_content`, `gridLibraryModel`, `obligation_Nagahama2022Grid_grid_fsync_stop_0/1`)
moved **verbatim** (checked by text) to `Proofs/Library.lean` / `Proofs/GridLibrary.lean`, full names
unchanged.  Decision **(b)** of the documented procedure (the precedent in
`ownscratch/ownership/apply.py`: an evidence file whose content moved and which became an umbrella
of imports): the pin moves one-for-one to the file that holds the declarations, hashes refreshed
(`ownership_apply.py`; the files before: `*.pre-review.json`).  No statement changed, no claim
fails; `data/work-registry.json` names declarations only (unchanged), not edited.  After: test OK,
`build_work_registry.py --check-ownership`: `stale_ownership_evidence: []`.

## 8. What still imports the old engine, and why

Direct importers of `Assemble.GraphRobots` or its old parts: the root; `SplitCheck.lean` (the
reference, with `SplitCheckProofs`/`SplitCheckVariants` behind it); the two old single-family
assemblers kept as references (`Assemble/GridEgo.lean`, `Assemble/ObliviousGridFull.lean`;
imported by `SplitCheck` and the root only); the old engine's own checks
(`GraphRobots/Sanity.lean`, `Survey/{ExplorationLuminous,ObliviousExploration,RingDeployment}/AssumptionChecks.lean`,
which check the sanity file's example axes against the claims, and
`Survey/ExplorationLuminous/Proofs/Engine.lean`: `model_ring/grid/torus_agents` over the old
`graphModel/gridModel/torusModel`, `frozen_not_admitted`, the old-axes form of
`twoNodeObliviousAlgorithm_admissible`; imported by the root only); and the family
**`ring-deployment`** (`Assemble/RingDeploymentTeam.lean`, `Survey/RingDeployment/{Models,Models/Common,Models/Oriented,Proofs}`).
Nothing of EL or OE needs it.  Converting `ring-deployment` needs a circle topology file and plane
assumption files (frames `chirality`, plane visibility, multiplicity `none` on the circle) that do
not exist yet: about one session, best done with the plane engine.

## 9. Checks (all after the last change, in the foreground; `checks-final.txt`)

| check | result |
|---|---|
| `LEAN_NUM_THREADS=3 lake build MobilityMatters` | OK, 11446 jobs |
| `lake env lean scripts/audit_axioms.lean` | 65687 theorems, 0 non-standard axioms (+60, §5) |
| `compare_claims.py --rev e87ac5cd` | 1876 declarations, IDENTICAL |
| `compare_models.py` | 1367 IDENTICAL but the 19 converted (+19 `parts_<v>`), each with its equality theorem; none `rfl` |
| `check_reachable.py` | 0 problems |
| `ownscratch/gen.py models --check` | every generated file is up to date |
| `scripts/test_*.py` | formalize_bounds OK, formalize_sector OK, linked_source_drift OK, ownership_obligation_links OK (after §7), reachability OK |
| `site/test_progress_snapshot.py` | 36 OK |
| headline (`build_progress.totals`, live; no page rebuilt) | 477 of 1461 |
| `check_closure.py` | exit 0; 746 files, 189 allow-listed |
| `sorry` / `native_decide` / `axiom` in added lines or new files | none |
| `git status verify/ site/` | untouched; no tracker status changed |

## 10. Did the design hold up?

Yes.  The two real engines fit the axis/value/topology shape with two small additions to axis
interfaces (`Start.designatedLights`; the properties `AdmitsSolo`, `AdmitsFaultFree`).  What was
new: (1) an **assembler argument that is not an assumption** (`perRobotLights`, a reviewed source
fact) — kept as an argument, recorded in the JSON as `extra_args`; (2) an **old model whose
admissibility groups the conjuncts differently** — equality by `propext`, through a common
"model of a predicate and a task" (`gridEgoModelOf`); (3) **old single-family engines kept as
references**, so the equality is with the model the variant actually had; (4) the "single-family
engines" were mostly not graph-robot engines at all — the inventory step paid for itself.
The properties-of-meanings device (instead of `P.x = Value.meaning`) is the right default for
generic lemmas: it restored both weakened lemmas and kept `GridOneRobot`'s at full generality.

## 11. Revised estimate for the plane, agent, search and matter engines (models and proofs)

Stage 3 took one session for 11 converted variants (2 engines, ~10 proof files) plus 19
decoupled; the inventory showed that "engines on top of X" can be independent paper models.

| engine | estimate (sessions) | notes |
|---|---|---|
| `Plane` (63 models; `PlaneAsync`, `PlaneArbitraryLights`, `PlaneEventModel`) | **5–7** | first an inventory like §0 here: some side engines may be paper models that only need decoupling; the view depends on several axes jointly (visibility, frames, multiplicity, lights); `ring-deployment`'s circle belongs here (+1) |
| `GraphAgents` (26 models; `GraphAgentsTeam`, `DynCap`, `Delay`, `ArbitraryLabels`, ~290 files naming it) | **5–7** | ~24 axes; proofs vary axes; use properties of meanings for the generic lemmas from the start |
| `Search` (61 models) | **3–4** | real-valued meanings; mostly a split by domain |
| `Matter` (43 models; `MatterTeam`) | **2–3** | claims read by a model definition |

Common lessons: inventory first (which side engines really sit on the engine); keep old assemblers
as references for the equalities; prefer properties of meanings over value equations in generic
lemmas; budget an ownership review whenever an evidence file is split.

## 12. Files (this folder)

`inventory.md`, `inv.py`, `inv-raw.txt`, `report.md` (this file), `stage-final.patch` (cumulative;
the tree but `scratch/READY.txt`), `save_patch.sh`, `new-files.txt`, `split_proofs.py`,
`move_grid.py`, `move_gridego.py`, `*.orig` (the files before the scripted moves), `measure3.py`,
`before.json`, `after*.json`, `measure-before.txt`, `measure-after*.txt`, `compare.py`,
`compare.md`, `coupling-variants-{before,after}.txt`, `closure-summary-{before,after}.txt`,
`closure_allowlist.before.txt`, `allowlist-candidates.txt`, `allowlist-changes.txt`, `bench.py`,
`times.tsv`, `timed-files.txt`, `decls.py`, `audit-files.txt`, `statement-audit.txt`,
`dumpthm.lean`, `thm-mods.txt`, `audit.log`, `ownership_apply.py`, `*.pre-review.json`,
`build-*.log`, `checks-tests.txt`, `checks-final.txt`.
