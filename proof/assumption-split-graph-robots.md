# The split of the graph-robot engine by assumption, stage 2: the proofs — report (13 Nov 2026)

Stage 2 restates the proofs of the 8 converted graph-robot variants over the per-assumption files,
so that they no longer need the old engine (`Assemble/GraphRobots.lean`, `Axes.lean`, `Ring.lean`,
`Triangular.lean`, …).  The pilot (stage 1, committed before `ae5c42ff`) is
`ownscratch/assumption-split/{design,report}.md`; the inventory and the decision per engine lemma
are in `inventory.md` (this folder).  The lane that did the work stopped on a rate limit after its
final build and measurements; this report was written by a second lane, which audited the
statements, did the ownership review, re-ran every check and wrote this file.  **Nothing committed.**

The working tree is exactly `stage-final.patch` (checked file by file against `git diff ae5c42ff`
plus the four new files), except `scratch/READY.txt` (not ours) and the ownership refresh of
section 6 (two records in `data/source-result-validation.json`).

## 1. Summary

* **Done.** Every proof file that reaches the 8 converted models is restated over the
  assumption files, except the three exploration-luminous files that also prove rows of variants
  built by the single-family engines (`Proofs`, `GridAll`, `ObliviousFsyncObstruction`).
  Of the 25 measured proof files that reached the old engine, 22 leave its closure.
* **The pilot's compromise is gone.** The 14 value files that stated their meaning in the old
  engine's guarded form (memory ×4, chirality ×2, exclusivity ×2, faults ×4, frame consistency ×2)
  now state the plain reading (`Faults.Crash.meaning.crash f e := CrashFaults f e`, the other
  clauses `True`; `Chirality.None.meaning.common := False`; `Memory.Lights.meaning.admissible c s
  := 1 ≤ c ∧ s = 1`; …).  The other values (scheduler, visibility, start, multiplicity, goal) were
  already plain: the old engine reads them by `match`, which reduces to the same term, so they stay
  `rfl`.  The old guarded form survives only in `SplitCheck.lean` (`memoryOf`, `faultsOf`, …, the
  old engine's readings, used to state the equalities).
* **Cost:** the 8 models are no longer definitionally the old engine's.  Each equality
  `model_<v> = assemble axes_<v> goal_<v>` is now proved (unfold, `simp only` with the 14 value
  theorems, `rw`, the topology theorem), not `rfl` (`rfl` was tried and fails, `eq_check.lean`).
* **No row theorem changed; no row weakened.**  Two helper lemmas gained hypotheses
  (section 3); neither is used by a row at a value where the old hypothesis-free form mattered.
* Every check passes (section 8): build, axioms (65627 theorems, 0 non-standard), claims
  IDENTICAL, models identical but the 8 with their equality theorems, reachability 0, generated
  files up to date, all `scripts/test_*.py` (ownership test after the review), site test,
  closure check, headline 477 of 1461.

## 2. What was restated, moved or left, per engine lemma

| old engine declaration | decision | where now |
|---|---|---|
| `triTask`, `triEnv`, `triGoal`, `triModel` | restated | proofs use `Topology.Triangular.task P` with the variant's `Models.parts_<v>` |
| `TriRobotProgram.startConfig` (+ `StartPolicy.pick`) | restated | new `Topology.Triangular.startConfig (S : Start.Meaning)`; proofs use `TriangularOneRobot.startDesignated` (abbrev at `Start.Designated.meaning`); `SplitCheck.triangular_startConfig_eq` (`rfl`) |
| `TriRobotAlgorithm.Admissible axes` | restated | `Models.parts_<v>.memory.admissible c s` |
| `Scheduler.holdsRun` | restated | `P.scheduler.run` |
| `Scheduler.holdsRun_of_fsync` | restated | new `Scheduler.Meaning.AdmitsFSync` + `Async/SSync/FSync.admitsFSync`; `SplitCheck.schedulerOf_admitsFSync` recovers the old lemma |
| `obliviousRingTask`, `obliviousRingEnv`, `obliviousRingModel`, `ObliviousRingProgram.StartOk` | restated | `Topology.RingWholeView.task/env P`; `StartOk .towerFree` became `Function.Injective` (the meaning of `Start.TowerFree`) |
| `assemble` (Bridge's `modelRingW`) | restated | `RingWholeView.assemble axesRingW goal_ring partsRingW`; `SplitCheckProofs.modelRingW_eq` |
| `AsyncRun`, `AsyncRun_iff`, `AsyncRun.of_fair`, `toAsync_trace` | moved verbatim | `Assumptions/Family/Scheduler/Async/Trace.lean` (full names kept) |
| `multiplicityReading`, `obliviousRingSystem`, `obliviousRingSystem_look_flip/_weak`, `ObliviousRingProgram.toAlgorithm`, `ObliviousRingProgram.Run` | moved verbatim (kept by name) | `Assumptions/Model/Topology/RingWholeView/System.lean`; 36 OE files vary the multiplicity *value* `d` (weak, strong, generic, `cases d`), so the value type stays; `SplitCheck.system_eq_obliviousRingSystem` (`rfl`) |
| `emptyCrashData`, `Execution.faultsOk` | moved verbatim | `Assumptions/Model/Faults.lean` |
| `restrictModel`, `restrictModel_assumptions` | moved verbatim | `Assumptions/Model/Precondition.lean` |
| everything else of the old engine (grid, torus, circle models, `graphModel`, `buildModel`, …) | left | still used by the single-family engines (`LuminousRing*`, `LuminousGrid*`, `LuminousTorus*`, `GridEgo`, `ObliviousGridFull`, `RingDeploymentTeam`) |

The moves were checked by the statement audit: the 14 moved declarations have the same text
(comments stripped) in their new file.

## 3. Statement audit (hand-written Lean files; `git diff ae5c42ff`)

Method: a parser (`decls.py`, scratchpad) extracts every declaration of the 46 changed or new
hand-written Lean files at `ae5c42ff` and in the tree (theorems: the text before `:=`; definitions:
the whole text; comments stripped), and matches them by full name.  Generated files (8 model
files, `SplitCheckVariants.lean`) and the root import list are left out (`compare_models.py` and
`gen.py --check` cover them).  Result: **0 removed, 14 moved verbatim (section 2), 16 added,
42 changed**.

### 3.1 Row theorems: unchanged

The trackers `verify/survey/exploration-luminous.md` and `oblivious-exploration.md` name 1190
backticked identifiers.  Of the declarations in the changed files that they name, 117 in total,
**107 have identical statements**; the other 10 are 2 moved verbatim (`AsyncRun.of_fair`,
`obliviousRingSystem`) and 8 helper lemmas cited in row prose as ingredients (`cons_solves`,
`light_solves`, `pair_solves`, `tri_solves`, `not_task_one`, `Bridge.explorable_of_task`,
`PeriodicBridge.native_task_fails_fixed`, `PeriodicObliviousTermination.native_terminating_task_fails`).
No obligation discharge (`obligation_*`, `lb_*`, `optimal_agents_*`, `Das2025Triangular_*`,
`GeneratedRing.*`, …) changed: every row theorem's statement is textually identical.
`compare_claims.py` says the 1876 generated claims are IDENTICAL.  No tracker was touched
(`git status verify/` clean), so no status changed.

### 3.2 Every changed public statement (old → new, reason)

**Value files (14 definitions, the compromise removed).**  `Exclusivity.Exclusive.meaning`
(`.exclusive = .exclusive → ∀ t i j, i ≠ j → …` → `∀ t i j, i ≠ j → …`), `Exclusivity.Towers`
(guard → `True`), `FrameConsistency.PerRobot/PerRound` (`.perRobot = .perRobot` / `.perRound =
.perRobot` → `True` / `False`), `Chirality.Common/None` (→ `True` / `False`), `Memory.FCom/FSta`
(guarded → `s = 1`), `Memory.Lights` (→ `1 ≤ c ∧ s = 1`), `Memory.Oblivious` (→ `c = 1 ∧ s = 1`),
`Faults.None/Crash/WeakByzantine/StrongByzantine` (four guarded clauses → the one live clause, the
other three `True`).  Reason: plain meanings.  Each is proved equal to the old reading in
`SplitCheck.lean` (`memory_oblivious`, …, `faults_strongByzantine`: by extensionality, was `rfl`).
Their lemmas (`clauses_iff`, `admissible_iff`, `not_common`, …) keep their statements; only proofs changed.

**Proof files, restated over the parts (meaning the same thing):**

| declaration | old | new |
|---|---|---|
| `TriangularConsistent.consAlg_admissible`, `TriangularTriangle.triAlg_admissible`, `TriangularLights.lightAlg_admissible` | `alg.Admissible Models.axes_<v>` | `Models.parts_<v>.memory.admissible alg.colours alg.states` |
| `TriangularConsistent.cons_solves`, `TriangularTriangle.tri_solves`, `TriangularLights.light_solves`, `TriangularPair.pair_solves` | `triTask Models.axes_<v> .explorationLuminous .perpetual alg w` | `Topology.Triangular.task Models.parts_<v> alg w` |
| `TriangularConsistent.round0_corr`, `TriangularLights.start_corr`, `TriangularPair.round0_corr`, `TriangularTriangle.round0_corr3`, def `TriangularOneRobot.bounce` | `prog.startConfig .designated w φ` | `startDesignated prog w φ` (defeq: `triangular_startConfig_eq`) |
| `Bridge.explorable_of_task_ring(_ssync)` | `obliviousRingTask axesRingW(SsyncW) .terminating p w` | `RingWholeView.task partsRingW(SsyncW) p w` |
| defs `Bridge.modelRingW`, `modelRingSsyncW` | `restrictModel (assemble axesRingW goal_ring) …` | `restrictModel (RingWholeView.assemble axesRingW goal_ring partsRingW) …`; equal by `SplitCheckProofs.modelRingW_eq`, `modelRingSsyncW_eq` |
| `PeriodicBridge.oblivious_execution_env`, `native_periodic_task_fails`, `native_task_fails_fixed` | over `obliviousRingEnv/Task Models.axes_ring_exclusive_perpetual` | over `RingWholeView.env/task Models.parts_ring_exclusive_perpetual` |
| `PeriodicCoverage.terminating_execution_env` | `(scheduler : Scheduler)`, env of `{axes_ring with scheduler}` | `(scheduler : Scheduler.Meaning)`, env of `{parts_ring with scheduler}` |
| `PeriodicCoverage.native_terminating_task_fails(_fixed)`, `PeriodicObliviousTermination.native_terminating_task_fails` | `(scheduler : Scheduler) (hs : scheduler ≠ .sequential)` … `¬ obliviousRingTask {axes_ring with scheduler} .terminating p w` | `(scheduler : Scheduler.Meaning) (hs : scheduler.AdmitsFSync)` … `¬ RingWholeView.task {parts_ring with scheduler} p w` — **more general** (any scheduler meaning that admits the FSYNC runs) |
| `SourceOperational.sourceRoundTask_implies_legacy_ssync`, `RingSafetyAdapter.repairedRoundTask_implies_legacy_ssync`, `RingSafetyAdapter.not_repairedRoundTask_of_not_legacy_ssync` | `{axes}` with `axes.start = .towerFree`, `axes.faults = .none`, `axes.scheduler = .ssync`; multiplicity `axes.multiplicity` | `{P} {d}` with `P.start = TowerFree.meaning`, `P.faults = None.meaning`, `P.scheduler = SSync.meaning`, `P.multiplicity = ⟨multiplicityReading d⟩`, `P.goal = kind.meaning` (two extra hypotheses that hold by `rfl` on the old engine's parts) |

The old statements follow from the new for the owned and support lemmas; this was checked in Lean
(`ownership_check.lean`, this folder: `old_native_task_fails_fixed`,
`old_native_terminating_task_fails`, `old_sourceRoundTask_implies_legacy_ssync`, plus
`task_exclusive_iff`, `task_ring_sched_iff`: the new task is the old one by the parts equality
and `Iff.rfl`; axioms standard).

**Flagged: two helper lemmas are weaker than before (extra hypotheses), neither a row:**

1. `TriangularOneRobot.not_task_one`.  Old: any `axes` with `start = .designated`, `faults =
   .none`, `scheduler = .fsync`, `1 ≤ φ ≤ 2`, **any exclusivity**.  New: any `P : Triangular.Parts`
   with the same hypotheses on its meanings **plus `hex : P.exclusivity = Towers.meaning`** and
   `hgl : P.goal = Perpetual.meaning` (the latter was fixed by the old `triTask … .perpetual`).
   So the exclusive case of the old lemma is lost (it held there: one robot cannot violate
   exclusivity).  Why: an arbitrary `Exclusivity.Meaning` may be `False`, so the proof needs the
   value.  Used by the rows `optimal_agents_triangular_fsync_perpetual(_chirality_phi2)` and the
   two `lb_Das2025Triangular_*` rows, both variants with towers — the rows are unchanged.  Small
   fix if wanted: take `hex : P.exclusivity = Towers.meaning ∨ P.exclusivity = Exclusive.meaning`.
2. `Bridge.explorable_of_task`.  Old: any `axes` with weak multiplicity, scheduler not
   sequential, tower-free start, no common chirality, towers, **any faults**.  New: adds
   **`hfaults : P.faults = None.meaning`** and `hgoal` (fixed before).  Used only by
   `explorable_of_task_ring(_ssync)` (faults none).  Same cause (an arbitrary fault meaning).

**Added (16):** `Scheduler.Meaning.AdmitsFSync`, `Async/SSync/FSync.admitsFSync`,
`Topology.Triangular.startConfig`, `TriangularOneRobot.startDesignated`, `Bridge.partsRingW`,
`Bridge.partsRingSsyncW`, `SourceOperational.SourceGoal.meaning`, `SplitCheck.schedulerOf_admitsFSync`,
`system_eq_obliviousRingSystem`, `triangular_startConfig_eq`, and in the new
`SplitCheckProofs.lean` `partsRingW_eq`, `partsRingSsyncW_eq`, `modelRingW_eq`,
`modelRingSsyncW_eq`.  Generated: `SplitCheckVariants.lean` gains 8 `parts_<v>_eq` theorems; the
8 `model_<v>_eq_assemble` keep their statements (proofs no longer `rfl`).

`Survey/ExplorationLuminous/Proofs.lean` and `GeneratedRing.lean`: proof bodies only
(`h.1 rfl` / `henv.2.2.1 rfl` → `h` / `henv.2.2.1`, the scheduler argument).

## 4. Proof files: cost and what still needs the old engine

Proof-text change per file (`git diff --numstat`, + / −): `TriangularOneRobot` 49/27,
`TriangularConsistent` 14/11, `TriangularLights` 11/9, `TriangularTriangle` 10/8,
`TriangularPair` 7/6, `Proofs` 2/2, `Bridge` 53/30, `SourceOperational` 33/9, `PeriodicCoverage`
23/23, `RingSafetyAdapter` 19/13, `PeriodicBridge` 11/15, `PeriodicObliviousTermination` 10/7,
`GeneratedRing` 6/4, `FiveSixNative` 2/1, and import lines only in `ExclusiveContracts`,
`PeriodicControl`, `PeriodicGeometry`, `CorrectedThree`.  Total 266 lines added, 169 removed in
18 files; most of it is mechanical (`intro _; exact x` → `exact x`, `intro h; cases h` →
`trivial`, scheduler arguments), the rest is the generic lemmas of section 3.2.

**Still in the old engine's closure:** `Survey/ExplorationLuminous/Proofs`, `GridAll`,
`ObliviousFsyncObstruction`.  `Proofs` also states the rows of `ring_async_stop`,
`ring_fsync_*`, `grid_async_stop`, whose models are built by `LuminousRing*` / `LuminousGrid*`,
which import the old engine (out of scope); the other two import `Proofs`.  Splitting `Proofs`
into one file per variant would free the `ring_oblivious_async_stop` rows; it is a file move with
no statement change, not done.

## 5. Measurements (method `measure2.py`; CPU from `times.tsv` and `ownscratch/bench/times.tsv`, one thread; "net" = CPU minus 3.7 s per file)

**Closure of the proof files** (files / lines / CPU-min (net); before = HEAD after the pilot,
`measure-before2.txt`; after = `measure-after.txt`):

| proof file | before | after |
|---|---|---|
| EL TriangularOneRobot | 78 / 18372 / 6.3 (1.54) | 62 / 12940 / 5.0 (1.19) |
| EL TriangularPair | 79 / 19170 / 6.5 (1.62) | 63 / 13739 / 5.1 (1.25) |
| EL TriangularLights | 80 / 20324 / 7.3 (2.33) | 64 / 14895 / 5.8 (1.91) |
| EL TriangularTriangle | 81 / 21528 / 8.2 (3.24) | 65 / 16101 / 6.7 (2.71) |
| EL TriangularConsistent | 82 / 22475 / 8.2 (3.24) | 66 / 17051 / 6.9 (2.85) |
| EL Proofs (old engine kept) | 112 / 34562 / 22.3 (15.37) | 115 / 34686 / 22.5 (15.37) |
| EL GridAll (old engine kept) | 114 / 35288 / 22.6 | 117 / 35412 / 22.8 |
| EL ObliviousFsyncObstruction (old engine kept) | 113 / 34577 / 22.4 | 116 / 34701 / 22.5 |
| OE Bridge | 87 / 23761 / 7.8 (2.41) | 75 / 19644 / 6.7 (2.10) |
| OE DivisibilityExport | 87 / 19827 / 7.0 | 73 / 15620 / 5.8 |
| OE GeneratedRing | 131 / 31728 / 11.7 (3.63) | 119 / 27642 / 10.6 (3.26) |
| OE GeneratedRingUpper | 132 / 31882 / 11.8 | 120 / 27796 / 10.7 |
| OE PeriodicCoverage | 80 / 19196 / 6.5 | 66 / 14986 / 5.3 |
| OE PeriodicObliviousTermination | 81 / 19450 / 6.6 | 67 / 15243 / 5.4 |
| OE RingSourceResults | 86 / 20376 / 7.0 | 72 / 16193 / 5.8 |
| OE PeriodicBridge | 74 / 18716 / 6.1 | 60 / 14493 / 4.8 |
| OE RingSafetyAdapter | 78 / 19693 / 6.4 | 66 / 15542 / 5.3 |
| OE RingRoundAsyncAdapter | 79 / 20361 / 6.5 | 67 / 16204 / 5.4 |
| OE RingAsyncImpossibilities | 81 / 20557 / 6.6 | 69 / 16400 / 5.6 |
| OE Repaired{RingThreshold,ScopedModel,ThreeWitness} | 102–104 / ~24300 / 8.6–8.7 | 90–92 / ~20150 / 7.5–7.7 |
| OE ExecutableRepairedWitness | 106 / 24814 / 8.9 | 94 / 20663 / 7.8 |
| OE SerialAsyncScopedModel | 103 / 25240 / 8.7 | 91 / 21083 / 7.6 |
| Variants OE FiveSixNative | 89 / 21586 / 7.4 | 75 / 17404 / 6.2 |
| Variants OE Model / Ring / RingSsync / RingRandomizedSsync | 73–75 / ~19000 / 6.5–6.7 | +1 file, +138 lines, +0.1 min (never used the old engine) |

So: −12 to −16 files, −17 % to −30 % lines, −1.0 to −1.5 CPU-min per freed proof file; the three
files that keep the old engine grow by 3 files (+0.2 min).

**Files rebuilt when one meaning changes** (files / CPU-min):

| change | before | after |
|---|---|---|
| scheduler `async` | 41 / 3.2 | 42 / 3.2 |
| visibility `phi-2` | 15 / 2.8 | 16 / 2.9 |
| faults `crash` | 10 / 0.7 | 11 / 0.8 |
| topology triangular | 15 / 2.8 | 16 / 2.9 |
| topology ring (φ-hop) | 15 / 1.1 | 16 / 1.3 |
| topology ring whole view | 33 / 2.5 | 57 / 4.8 |
| multiplicity `strong` | 33 / 2.5 | 34 / 2.5 |
| core (`Core.lean`) | 265 / 25.6 | 268 / 25.8 |
| old engine `Axes` | 195 / 20.6 | **136 / 13.6** |
| old engine `Ring` | 190 / 20.2 | **131 / 13.2** |
| old engine `Triangular` | 190 / 20.2 | **131 / 13.2** |

The whole-view topology goes up (33 → 57) because the OE proofs now depend on the topology file
they are stated over (they used to depend on the old engine instead) — the expected direction.
The old engine's parts each lose 59 files.

**Coupling** (`coupling_report.py --variants`): OE statement change 16.5/34 → 17.5/35, model
change 18/22 → 19/22, closure median 134 → 127.5 files (8.1 → 7.7 min); EL closure median 81 → 82;
all variants 67 → 66.5.  **`check_closure.py --summary`**: OE proof files median 51.5 → 39.5, p90
85 → 71, max 111 → 97; all 737 files median 49 → 47, p90 80 → 79.

**Why a change to `Core` still rebuilds ~268 files**, and what would reduce it.  `Core.lean`
(614 lines) holds the enumerated value types of all axes, `GraphRobotAxes`, `axesToAssumptions`
and the atlas tags.  It is imported by every value file, every topology assembler, the old engine
— and through the old engine by the 30 variants of the single-family engines (42 files import the
umbrella `Assemble.GraphRobots`: `GridEgo`, `ObliviousGridFull`, `RingDeploymentTeam`,
`Luminous*`, their generated models, `AssumptionChecks`, …) and all their proofs — and by every
converted model (`axes_<v> : GraphRobotAxes`, `assumptions := axesToAssumptions axes goal`).  So
it sits under every model of the class.  To reduce it: (1) convert the single-family engines (or at
least make them import the parts they use rather than the umbrella) — that alone takes the 131
files under the old engine off most changes of `Core`; (2) split `Core`: each value type into its
axis file, `GraphRobotAxes` + `axesToAssumptions` into a leaf; (3) longer term, give a variant its
survey assumption ids directly instead of a typed `GraphRobotAxes` record, so that no model
depends on the type of every axis.  Even then a change of `axesToAssumptions` rebuilds every model
of the class and its dependants; that is inherent.

## 6. Ownership review

`test_ownership_obligation_links.py` failed with 2 stale records; the lane had already refreshed
5 others (inside `stage-final.patch`).  Procedure of `docs/canonical-formalization-plan.md` §6
and `ownscratch/ownership/NOTES.md`: the pinned SHA-256 of each stale file equals its blob at
`ae5c42ff` (so the staleness is this task's), the owned declarations were compared, the changed
definitions read.

| record | stale evidence | owned declarations whose statement changed | decision |
|---|---|---|---|
| `ring-periodic-exclusive-obstruction` | `PeriodicBridge`, `ExclusiveContracts`, `PeriodicGeometry`, `PeriodicControl` | exports `PeriodicBridge.native_periodic_task_fails`, `native_task_fails_fixed`: the task is now `RingWholeView.task Models.parts_ring_exclusive_perpetual`, which is the old `obliviousRingTask Models.axes_ring_exclusive_perpetual .exclusivePerpetual` (`task_exclusive_iff`: rewrite with `parts_ring_exclusive_perpetual_eq`, then `Iff.rfl`); the old statement is derived in `ownership_check.lean`.  Canonical theorem and the 10 components unchanged; the other three files changed imports only | (a) refresh |
| `ring-terminating-divisibility-obstruction` | `PeriodicObliviousTermination`, `PeriodicBridge`, `PeriodicCoverage` | export `PeriodicObliviousTermination.native_terminating_task_fails`: generalised to any scheduler meaning admitting FSYNC; the old form (any `s ≠ .sequential`) follows by `schedulerOf_admitsFSync` and `task_ring_sched_iff` (checked).  Canonical theorem, other exports, components unchanged | (a) refresh |
| (already refreshed by the lane, reviewed) `ring-crash-perpetual-oblivious-fsync-obstruction`, `grid-three-two-colours-bounded-formal-model`, `ring-crash-terminating-fixed-pattern-obstruction`, `ring-myopic-three-ssync-obstruction` | `ExplorationLuminous/Proofs.lean` | none: two proof-body lines | (a) correct |
| (same) `ring-even-team-exclusive-perpetual-formal-model` | `SourceOperational.lean` | none owned; the unowned support `sourceRoundTask_implies_legacy_ssync` changed, its old form is derived (`old_sourceRoundTask_implies_legacy_ssync`) | (a) correct |

No record moved content, no claim fails.  Edit: `ownership_apply.py` (this folder) rewrote the
evidence hashes of the two records only (`source-result-validation.pre-review.json` is the file
before).  `data/work-registry.json`: its `result_ownership` already equals the validator's output
(checked; the stored summary carries no hashes), so it was not edited.  After: the test passes
(17 tests OK); `build_work_registry.py --check-ownership`: `stale_ownership_evidence: []`.

## 7. Allowlist changes (`scripts/closure_allowlist.txt`)

Lowered (7; closure −14 each): `ExecutableRepairedWitness` 88 → 74, `GeneratedRing` 110 → 96,
`GeneratedRingUpper` 111 → 97, `RepairedRingThreshold` 85 → 71, `RepairedScopedModel` 86 → 72,
`RepairedThreeWitness` 84 → 70, `SerialAsyncScopedModel` 85 → 71.  Removed (6; now within the
budget of 60): `Bridge` (68 → 54), `DivisibilityExport` (66 → 52), `RingAsyncImpossibilities`
(63 → 49), `RingRoundAsyncAdapter` (61 → 47), `RingSourceResults` (65 → 51), `SerialBatchAdapter`
(71 → 57).  No entry raised.  `check_closure.py`: 228 allow-listed (was 234).

## 8. Checks (all re-run by this lane, in the foreground, 13 Nov 2026)

| check | result |
|---|---|
| `LEAN_NUM_THREADS=3 lake build MobilityMatters` | OK, 11432 jobs, no error, no `sorry` |
| `lake env lean scripts/audit_axioms.lean` | 65627 theorems, 0 non-standard axioms |
| `compare_claims.py --rev e87ac5cd` | 1876 declarations, IDENTICAL (exit 0) |
| `compare_models.py` | 1367 IDENTICAL but the 8 converted models (+ 8 new `parts_<v>`), each with its equality theorem (exit 0) |
| the 8 equality theorems | all exist (`#check`, `eq_check.lean`), standard axioms; **none is `rfl`** any more: each is proved by `unfold`, `simp only` with the 14 value theorems, `rw [parts_<v>_eq]` and the topology theorem `assemble_eq_ring/triangular/ringWholeView`; a direct `rfl` fails (checked) |
| `check_reachable.py` | 0 problems |
| `ownscratch/gen.py models --check` | every generated file is up to date |
| `scripts/test_*.py` | formalize_bounds 35 OK, formalize_sector 11 OK, linked_source_drift 20 OK, ownership_obligation_links 17 OK (after section 6), reachability 1 OK |
| `site/test_progress_snapshot.py` | 36 OK |
| headline | 477 of 1461 (computed live from the trackers by `build_progress.totals`; no page rebuilt) |
| `check_closure.py` | exit 0 (737 files, budget 60, 228 allow-listed) |
| no `sorry` / `native_decide` / `axiom` in any added line | checked by grep |

**Theorem count 65618 → 65627 (+9).**  Written theorems: +18 (3 `admitsFSync`, 3 in
`SplitCheck`, 4 in `SplitCheckProofs`, 8 generated `parts_<v>_eq`), none removed.  The other −9
are compiler-generated auxiliary theorems (`_proof_N`, equation lemmas) of the files whose
definitions and proofs became shorter; they were not attributed one by one (that needs a build of
`ae5c42ff`).

## 9. Did the design hold up?

**Yes, with two qualifications.**  The axis/value/topology structure took the proofs without a
change of shape: every proof was restated over `task P` / `env P` with the variant's `parts_<v>`,
or over a varied `{parts_<v> with scheduler := S}`, exactly where the old proofs varied an axis.
Clean meanings made several proofs shorter (`intro _; exact x` → `exact x`).  The cost was
modest — 435 changed lines over 18 proof files, 4 of them import-only.

What was awkward:
* **Generic lemmas.**  A lemma over "any axes with these values" becomes a lemma over "any
  `Parts`", and a `Parts` may hold *any* meaning, so the lemma needs an equation for every
  component the proof touches (`P.faults = None.meaning`, `P.exclusivity = Towers.meaning`).
  Where the old lemma held for every value of an axis it did not mention, the new one silently
  loses those values (section 3.2: `not_task_one`, `explorable_of_task`).  A future lane should
  state such hypotheses as a disjunction over the values, or quantify over the value type and use
  `…Of v` — and the audit should look for this.
* **No more `rfl`.**  The model equalities need proofs, and models that proof files build
  themselves (`Bridge.modelRingW`) need their own equality file (`SplitCheckProofs.lean`), which
  only the root may import.
* **The multiplicity value stays.**  36 OE files are generic in the value `d : Multiplicity`
  (`cases d`), so `System.lean` keeps the old names over the value type; restating them over
  `Multiplicity.Meaning` would touch ~480 occurrences for no gain in closure.
* **Ownership hashes churn.**  7 records went stale for import or proof-body changes; each needs
  a review.
* **`Proofs.lean` mixes variants of two engines** and keeps the old engine in three closures.

## 10. Revised estimate for the plane, agent, search and matter engines (models **and** proofs)

The pilot estimated models only.  From the two stages here (8 variants, ~25 proof files: about two
sessions in all, one of them for the proofs), a realistic estimate with proofs:

| engine | model files / proof files naming it | sessions (models + proofs) | main risks |
|---|---|---|---|
| `Plane` | 63 models; many proofs (`PlaneAsync`, `PlaneArbitraryLights`, `PlaneEventModel` side engines) | **6–8** | the view type depends on several axes at once (visibility, frames, multiplicity, lights), so meanings interact; generic-axes lemmas as in §9 |
| `GraphAgents` | 26 models; ~292 files name it | **6–8** | ~24 axes, side engines (`GraphAgentsTeam`, `DynCap`, `Delay`, `ArbitraryLabels`); proofs vary axes; the volume of proof text |
| `Search` | 61 models | **3–4** | real-valued meanings (speeds, domains); few axes, mostly a split by domain |
| `Matter` | 43 models | **2–3** | `MatterTeam` side engine; claims read by a model definition |

Common risks: weakening a generic lemma without noticing (budget an audit like section 3 per
engine); `rfl` model equalities lost once meanings are plain (budget the equality proofs); files
that mix engines (like `Proofs.lean`) keep the old engine alive; ownership reviews on every
evidence file touched; and the old engine cannot be deleted until its side engines are converted,
so the `Core` rebuild cost stays until then.  Doing the single-family graph-robot engines first
(`GridEgo`, `ObliviousGridFull`, `RingDeploymentTeam`: ~1–2 sessions; `Luminous*`: 2–3) would
free `Proofs.lean` and cut the `Core` cost — a better next step than a new engine.

## 11. Files (this folder)

`inventory.md`, `report.md` (this file), `stage-final.patch` (cumulative; the tree),
`stage-1-4.patch`, `stage-A.patch`, `measure2.py`, `measure-before2.txt`, `measure-after.txt`,
`closure-summary-{before,after}.txt`, `coupling-variants-{before,after}.txt`, `allowlist-changes.txt`,
`times.tsv`, `thm-after.txt`, `touched.txt`, `audit.log`, `build-*.log`, `checks-*.txt`;
added by the second lane: `ownership_check.lean`, `eq_check.lean`, `ownership_apply.py`,
`source-result-validation.pre-review.json`, `work-registry.pre-review.json`.
