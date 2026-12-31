# The split of the graph-agent engine by assumption — Stage C (13 Nov 2026)

Uncommitted.  Cumulative patch: **`stage-C2a.patch`** (tracked changes but `scratch/READY.txt` and
`site/`, plus the one new file of `new-files-C.txt`: `Assemble/GraphAgents/SplitCheckVariants.lean`);
earlier sub-step patches `stage-C1a…g.patch` (**`stage-C1g.patch` also holds foreign `site/` changes
made by someone else at 22:34 — use `stage-C2a.patch`**).  Stages A–B are committed at 27cb0429.
**C1 is done, C2 is done for `assembleKnown` (C2a), and every check passes after the last change**
(the only failures are foreign untracked files).  The other four side builders are left (§8).

## Progress log
* C1a: 15 family goal records moved verbatim engine → core (`move_goals.py`); `Compose.composeU/T/TCounted/TSpace_teamAt`;
  table `graphagent_assumption_files.json` (+core, assembler, parts, goals, a `meaning` per value); generator `GA_SPLIT_*`,
  `ga_leaf`, `emit_ga_split_check`; 64 models composed; `SplitCheckVariants.lean` builds (9 229 jobs, all `rfl`).
* C1b: first proof fixes (3 import lines; axes named in 6 files).
* C1c: `Decidable` instance fields for the 12 guard Props of the meanings; dispersion `unfold` sites.
* C1d: multi-line `unfold` sites; TreeDiks, LabelledArbitrary, TreeSilentLower.
* C1e: TreeLog/TreePolylog rows.  **Full build green, 11 704 jobs.**
* C1f: `compare_models.py` `ga_converted` → IDENTICAL but 235 converted (171 + 64) and 1 exception.
* C1g: all checks (§7); ownership record refreshed; allowlist; measurements.
* C2a: `assembleKnown` → `Compose.composeKnown`; exploration `known-n` converted (`rfl`); no proof edit;
  ownership hash of `Models/KnownN.lean` refreshed; all checks rerun (§7).

## 1. What C1 did (engine side)
* **Core** (`Assemble/GraphAgents/Core.lean`): the **15 family goal records** (`dispersionGoal`, …,
  `treasureHuntGoal`) moved verbatim from `Assemble/GraphAgents.lean` (`move_goals.py`, full names kept),
  so a family's `Models/Common.lean` (`familyGoal := <family>Goal`) needs the core only.
* **Compose**: `composeU_teamAt`, `composeT_teamAt` (the old proof over `cond knowsBound`),
  `composeTCounted_teamAt`, `composeTSpace_teamAt` (`rfl`).
* **Meanings**: an instance-implicit field `[dec… : Decidable …]` (and `attribute [instance]`) for each
  guard Prop — communication/faults/node-memory `isNone`, direction `isUndirected`, topology
  `connected`, goal `isBlackHole`/`isExploration`/`isRendezvous`, knowledge `isUnknown`, start
  `isSimultaneous`, termination `isPerpetual` (9 axis files).  The value files are unchanged (the field
  is filled by instance synthesis; every guard is an `=` of two constructors or `True`).  Reason: `by
  decide` on a guard (`fun h => absurd h (by decide)`, in the proof files) no longer saw an `=`
  once the model is composed.  No reading changed (the `rfl` checks hold).
* **Table** `scripts/graphagent_assumption_files.json`: `core`, `assembler` (module, check file,
  `Parts`, the four builders → `compose`, `composeT`, `composeTCounted`, `composeTSpace`), `parts`
  (field ↔ survey axis), `goals` (15 families), and `meaning` per value.

## 2. The generator (`scripts/generate_models.py`)
`GA_ASSUMPTION_FILES`, `GA_SPLIT_BUILDERS`, `GA_OLD_ENGINES`, `ga_leaf`, `ga_parts_block`,
`emit_ga_split_check`.  For a graph-agent family (`kind == "graphagents"`) whose model builder is
`assemble`, `assembleT`, `assembleTCounted` or `assembleTSpace` (no override, no exclusion) — and for
the 7 rendezvous `model_<v>_bounded_labels` (plain `assemble`):
* `parts_<v> : Compose.Parts` (one value file per axis, the family goal file);
* `model_<v> := Compose.compose… axes_<v> familyGoal <false|true> parts_<v>` (the old `epochs` flag);
* the model file imports `GraphAgents.Core`, `GraphAgents.Compose`, its 15 value files and its goal
  file, and no old engine — but a side engine another model of the same file still uses (the 7
  rendezvous files keep `GraphAgentsDelay` or `GraphAgentsArbitraryLabels`);
* `model_<v>_teamAt` keeps its statement; its proof is `exact Compose.composeT_teamAt _ _ _ _ u w`
  (`composeTCounted_teamAt` for the counted ones; `rfl` for `assembleTSpace`, as before);
* `Models/Common.lean` of a family with a composed variant imports the core instead of the engine (and
  no longer `GraphAgentsDynCap`); the family umbrella `Models.lean` imports the core instead of
  `GraphAgents`/`GraphAgentsTeam` (side engines kept);
* the generated **`Assemble/GraphAgents/SplitCheckVariants.lean`** (imported only by the root): for
  each converted model `<family>.parts_<v>_eq : parts_<v> = partsOf axes_<v> familyGoal := rfl` and
  `<family>.<model>_eq_<builder> : <model> = <builder> axes_<v> familyGoal [true] := rfl`.
  **All 128 are `rfl`; none is proved otherwise.**  The generator stops if the count is not 64.
* `scripts/compare_models.py`: `ga_converted` accepts a changed `model_<v>`/`model_<v>_bounded_labels`
  of a graph-agent family only if its equality theorem (exact text, `:= rfl`) is in the check file
  and the root imports it; an added `parts_<v>` only with its `parts_<v>_eq`.

**Converted: 65 models** (C1: 64; C2a: `known-n` with `composeKnown`, `= assembleKnown axes_known_n familyGoal true := rfl`) — C1's 64: `assembleT` 23, `assembleTCounted` 18, `assembleTSpace` 2, `assemble` 21
(exploration 8: `stop`, `perpetual`, `trees-*` ×3, `directed-labelled`, `dynamic-labelled`,
`dynamic-ring`, all with `epochs := true`; treasure-hunt 4; rendezvous 2 plain
(`anonymous-trees-simultaneous`, `async-anonymous`) + 7 `_bounded_labels`).  The form of every
equality theorem: `<model> = <old builder> axes_<v> familyGoal [true] := rfl`.

## 3. Proof files: every edit (no statement's meaning changed)
**Imports (3 files):** `import MobilityMatters.Assemble.GraphAgents` added to
`Survey/Exploration/ProofsLemmas.lean`, `Survey/Exploration/StopImpossible.lean`,
`Survey/TreasureHunt/Proofs.lean` (they used the engine's readings, reached before through the models).

**Proof bodies (unavoidable; 24 files, `git diff` of the patch):** three kinds, each restoring exactly the
term or goal the old model gave.
1. **`unfold … model_<v>` → `rw [show model_<v> = <old builder> axes_<v> familyGoal from rfl]`**
   (17 sites, `fix_unfold.py`, list `unfold-sites.txt`): the goal after the step is the old one.
   Dispersion `AsvlRows` (3), `IDDFSRows` (2), `GroupDFSRows` (2), `TourWalkRows` (4), `CoverDFSRows`
   (1), `UniformRotorUpper` (1); CollaborativeExploration `GroupDFSTransfer` (4), `CoverDFSTransfer` (1).
   (Without it the composed model's `Algo` is a subtype the proofs' lemmas cannot unify with, or
   `isDefEq` times out.)
2. **The axes (or goal) named where an old lemma inferred them from the model's type** (`fix_sites`
   style; the elaborated term is the one the metavariable was solved to before):
   `Exploration/ChooseNext` (lines 186–187, 192, 234), `TreesPerpetualUpper` 48 (`def cnAlg`),
   `TreeDiks` 671, 681, 900, `TreeDiksStack` 627–628, 633, 648–649, 654, `IncDFS/Upper` 328 (`def
   dfsAlg`), 377, 389, 400, `TreeLog/Rows` 295, 298 (`def logAlgR/S`), 338–339, 342, 352–353, 356,
   `TreePolylog/Rows` 34 (`def polyAlg`), 266; `Rendezvous/LabelledTrees` 294 (`def wfmAlgo`), 301, 318,
   `LabelledArbitrary` 794, 857, 887; `TreasureHunt/Proofs` 501, 504, 510, 513 (`InstanceOk_congr`
   with its two axes); `CollaborativeExploration/TreeSilentPrecondition` 116, `TreeSilentLower` 251
   (`assembleUniform_admits ax familyGoal (epochs := false)`); `GatheringGraphs/Proofs` 473, 478,
   `HiroseImpossibility` 644, `Decontamination/Proofs` 898 (`show assembleT axes_<v> familyGoal = _`).
3. **`Exploration/KnownMemoryBridge` 159** (`def asStopAlgorithm`): the proof of the `Prop` component is
   wrapped in `show GraphAgentProgram.Admissible axes_stop a.1.program by …` (same tactic).

**To flag:** in three theorem *statements* the text changed although the statement did not:
`ChooseNext.chooseNext_solves_all` and `TreeDiksStack.stack_solves_return`/`stack_solves_stop` write
`⟨alg, X_admissible _⟩` in their type; the `_` must now be written (`axes_trees_perpetual`,
`axes_trees_return`, `axes_trees_stop`), which is the value the elaborator assigned to it before (the
only solution of `Admissible ?axes p =?= Admissible axes_<v> p`).  The elaborated statements are the
same terms; no other statement text changed.  Similarly the `def`s `cnAlg`, `dfsAlg`, `logAlgR`,
`logAlgS`, `polyAlg`, `wfmAlgo`, `asStopAlgorithm` changed only the proof of their `Prop` component.

## 4. Changed public statements (engine side)
None of a row, a model or a proof file.  Moved verbatim: 15 goal records (engine → core).  New: 4
`compose*_teamAt`, 12 `Decidable` fields of 9 `Meaning` structures (+ `instance` attributes).

## 5. Measurements (`measure.py` → `after-C1.json`; 77 new/changed files re-timed, 1 thread, `times.tsv`)
| | before (A) | after B | **after C1** |
|---|---|---|---|
| model files with the old engine in closure | 72/72 | 72/72 | **15/72** (5 dispersion dynamic/directed, `KnownN`, 8 rendezvous with a side model, dynamic-exploration `ring`); **after C2a 14/72** (`KnownN` freed) |
| 72 model closures, median files / lines / net CPU-min | 48 / 22 380 / 1.23 | 61 / 23 022 / 1.17 | 69 / **14 112 (−37 % vs A)** / **0.82** |
| of the 110 proof files that reach the 72 models, with the old engine | 110 | 110 | 108 |
| proof closures, median | 68 / 26 002 / 1.49 | 81 / 26 642 / 1.44 | 114 / 28 316 / 1.40 |
| **rebuilt when the meaning changes** (files / CPU-min) | | | |
| timing `sync` | — | 4 / 0.2 | 183 / 10.0 |
| faults `crash` | — | 4 / 0.3 | **43 / 3.4** |
| topology `ring` | — | 4 / 0.2 | **55 / 4.5** |
| goal dispersion | — | 4 / 0.2 | 78 / 4.6 |
| axis file `Faults` | — | 9 / 0.3 | 256 / 14.7 |
| `Compose` | — | 4 / 0.3 | 251 / 14.6 |
| core | — | 438 / 16.9 | 439 / 21.3 |
| **old engine `GraphAgents.lean`** | 355 / 16.6 | 356 / 16.6 | **217 / 16.3** (after C2a 213 / 16.2) |
| `GraphAgentsTeam.lean` | 235 / 11.2 | 236 / 11.2 | **128 / 10.4** |
After C2a (`after-C2a.json`): model closures median 69 files / 14 119 lines / 0.82 net CPU-min; proof files with
the old engine 107 of 110; `Compose` rebuilds 254 files, old engine 213; `check_closure --summary` unchanged.
(Raw file counts rise — one file per value; lines and net CPU of the model closures fall.  A value
file is now read by the models that use it and their proofs.  CPU of C1 uses the re-timed files, so
totals are not strictly comparable with B.)
`check_closure --summary` (assumption library = one file): CollaborativeExploration median 67 → 68,
Exploration 53 → 54, Rendezvous 63 → 64, Dispersion p90 91 → 92, Decontamination/GatheringGraphs/
TreasureHunt max +1; all 756 → 758 files (+2 foreign untracked), median 46.
**Allowlist 208 → 208 entries**: 65 raised by +1 (cause written in each line: the composed model files
bring `Assemble/GraphAgents/Compose.lean` while the proof file still needs the old engine; checked by
script for each), 2 lowered (`Dispersion/AsvlSolver` 78 → 75, `Dispersion/IDDFSSolver` 62 → 59).

## 6. What still imports the old engine
`Assemble/GraphAgents.lean` reverse closure **213 files after C2a** (217 after C1; was 356): the 14 model files of §5, the
side builders (`GraphAgentsArbitraryLabels`, `GraphAgentsDelay`, `GraphAgentsDynCap`,
`GraphAgentsDynamic(Embed)`, `GraphAgentsFacts`, `DirectedAgents`, `CollaborativeExploration`,
`GraphAgentsTeam`), `SplitCheck`, `Sanity`, the root, and **the proof-side files (107 of the 110 that reach the models)** (they use the old
readings: `InstanceOk`, `graphTask`, `assembleUniform_admits`, `initialConf`, …).
`GraphAgentsTeam.lean`: 128 files.

## 7. Checks (after the last change, foreground)
| check | result |
|---|---|
| `LEAN_NUM_THREADS=3 lake build MobilityMatters` | OK, 11 704 jobs (`build-C1.log`; after C2a `build-C2a.log`) |
| `audit_axioms` | after C2a **66 948** (+2: `parts_known_n_eq`, `model_known_n_eq_assembleKnown`); after C1 **66 946** theorems, 0 non-standard (HEAD 66 806, **+140** = 128 in `SplitCheckVariants` + 4 `Compose.compose*_teamAt` + 8 automatic `Meaning.mk.congr_simp` of the structures that gained a `Decidable` field (realised in `SplitCheck`); outside the graph-agent modules net 0; `thm-C1.txt`) |
| `compare_claims --rev e87ac5cd` | 1876 IDENTICAL but the 2 listed exceptions |
| `compare_models` | IDENTICAL but the **236** converted (171 earlier + 65 graph-agent) and the 1 listed exception |
| `check_reachable` | 7 problems, all **foreign untracked**: `Dispersion/DirectedBFS`, `Exploration/DiksLower{,/Abstract,/Bridge}`, `ExplorationLuminous/DattaLower{,/Abstract,/Bridge}` (two new since B) |
| `gen.py models --check` | every generated file is up to date |
| `scripts/test_*.py` | bounds, sector, linked_source_drift OK; ownership OK **after refreshing one record** (below); reachability fails only on the 7 foreign files |
| `site/test_progress_snapshot.py` | OK |
| headline | **477 of 1461** (progress page built into the scratchpad) |
| `site/build_results.py` (output to the scratchpad) | every declaration of `results_src/rendezvous-labelled-trees.md` found (`minLabel`, `needsOmegaTimeT_D`, …); only "broken links" from the redirected folder; no site file written |
| `check_closure.py` | exit 0, 758 files, 208 allow-listed |
| sorry / native_decide / axiom in added text | none |

**Ownership refresh** (`data/source-result-validation.json`, record
`known-size-memory-cycle-formal-model`, copy before: `source-result-validation.preC.json`): 3 evidence
hashes were stale — `Exploration/StopImpossible.lean` (one import line), `Exploration/Models/Common.lean`
(engine import → core), `Exploration/KnownMemoryBridge.lean` (the `Prop` proof inside the helper
`asStopAlgorithm`, not an owned declaration).  The owned declarations (canonical, exports, components)
are textually unchanged; the owned models are `model_known_n` (unchanged) and `model_stop` (converted,
`= assemble axes_stop familyGoal true` by `rfl`).  So the record was refreshed in place (3 hashes).
After C2a, the same record's evidence file `Exploration/Models/KnownN.lean` (the owned model `model_known_n`, now `composeKnown`, `= assembleKnown … := rfl`) was refreshed in place too (1 hash).  No other record needed a refresh.

**Foreign site changes:** 903 `site/assumptions/a/*.html`, `site/index.html`, `site/layout.py`, `site/build_assumptions.py` were modified by someone else at 22:34–22:36 (a "Contributor guide" nav link); my site runs wrote only to the scratchpad.  Not touched, not in my patch.

**Foreign files:** `Exploration/DiksLower/Bridge.lean` (untracked, a student's) uses `registerBits`,
`usedRegs` of the old engine and reaches `Exploration.Models.Stop`; it no longer gets the old engine
through the model — it already had unrelated errors at Stage B; not touched.

## 8. What is left of the class
1. **C2 — the side builders** (`assembleKnown` done in C2a; the rest ≈ ½–1 session):
   * `GraphAgentsArbitraryLabels.assemble` (3) and `GraphAgentsDelay.assemble`/`assembleAnon` (5):
     their own `InstanceOk` (labels unbounded) / `taskD`, `TimeBoundD`, `instanceBitsD` over delayed
     runs — copy them over `Parts` (ids, faults, timing, goal meanings) in a small
     `Assemble/GraphAgents/Delay.lean`, then the 8 rendezvous model files leave the old engine;
   * `assembleCap` (3 dynamic dispersion) and `DirectedAgents.assemble` (2): own systems; compose only
     their readings of the axes (timing, start, node memory, `InstanceOk`), the system stays.
2. **Restating the proofs over the parts** (3–5 sessions): 108 proof files use the old readings;
   dispersion and exploration first, by cluster; the 24 files edited here are the first candidates.
3. The guards stay guards (now decidable); plain once no proof unfolds them.
* C2a: `assembleKnown` → `Compose.composeKnown` (`cond knowsBound (withBoundFixed (compose …)) (compose …)`); exploration `known-n` converted (`model_known_n_eq_assembleKnown := rfl`); no proof edit; build green 11 704; ownership hash of `Models/KnownN.lean` refreshed.  Patch `stage-C2a.patch`.
