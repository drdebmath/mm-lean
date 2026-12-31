# Plane engine split by assumption — Stage C (13 Nov 2026)

Uncommitted.  Cumulative patches: `stage-C2.patch` (C1 + C2; it also holds the first generator
edits), **`stage-C3.patch`** (everything: tracked changes but `scratch/READY.txt`, plus the 3 new
files of `new-files.txt`: `Assemble/Plane/{EventCore,Uniform,SplitCheckVariants}.lean`).  Stage B
was committed at 64fbd194.  **All three steps are done, and every check passes** (the only
failures are the foreign untracked files, as before).

## C1 — the event branch over the parts
The event semantics does **not** read every axis at once, so it has no joint file.  Split:
* **Type layer** (what an event run *is*): `Assemble/Plane/EventCore.lean`.  18 declarations moved
  verbatim from `Plane.lean` (`move3.py`; full names kept): `PlaneEvents.planePaths` (with the
  routing field `keepLight`), `PlaneAlgo.NoKeep/NoHalt` (+2 lemmas), `planePaths_plain`,
  `PlaneEvents.gatheredAt`, `PlaneEventRun`, `.posAt`, `PlaneEventCrash`, `.HaltsAt`, `.Halts`
  (routing field `terminate`), `.not_halts`, `.EpochOn`, `.EpochsOn` (+3 lemmas).  It imports the
  core and the generic `PlaneEventModel` only.  Like the round runs, it is indexed by the whole axes
  record (the system of the program) and reads no meaning.
* **What a variant asks of an event run**, from the parts (`Compose.lean`): `Parts.framesOkRun` (the
  frames' `group` under the routing `unit`), `Parts.eventAdmitted` (start, frames, `AtMostFaulty
  (X.faults.budget axes k)`, fairness with termination), `Parts.events : EventReadings` (meets /
  solves / timeBound).  The goal's event reading is two new fields of the goal meaning,
  `holdsEv`/`holdsEvFrom`, read with the faults meaning (`ifNone`, `isCrash`), written in each of the
  five goal files in the old order and nesting.
* `Parts.readings` and `compose` **take no event argument any more**.
* Checks (`SplitCheck.lean`): `eventAdmitted_eq` (every axes: `rw` with `faultsOf_budget`,
  `framesOf_group`), `holdsEv_eq`, `holdsEvFrom_eq` (`cases` + `rfl`), `ev_eq`, `readings_eq`, and
  **`assemble_eq_compose : assemble axes goal = compose axes goal (partsOf axes goal)`** for every
  axes record and goal.  `assemble = modelOf (oldReadings …)` is still `rfl`.
* The old readings (`PlaneEventAdmitted`, `framesOk(Run)`, `PlaneGoal.holdsEv(From)`,
  `PlaneEventSolves/Meets/TimeBound`, `EventAsync`, `atomic`) stay in `Plane.lean` (proofs use them).

## C2 — the team from the instance over `compose`
* `Assemble/Plane/Uniform.lean`: 12 declarations moved verbatim (`move4.py`): `idleState`, `idleLight`,
  `idleCompute`, `idlePlaneAlgo`, `reindexPlaneView` (+2 simp lemmas), `PlaneUniformProgram`, `.run`,
  `.ofProgram`, `.run_ofProgram`, `TeamOk.exists`; plus 2 **new** theorems, the two halves of the old
  `idlePlaneAlgo_admissible` that read no meaning (`idlePlaneAlgo_lightConstraint`, same proof;
  `idlePlaneAlgo_stateBlind`).
* Algorithm axis: new Prop field `holds_of_stateBlind` (a program that does not read its state meets
  the constraint; `fun _ h => h` deterministic, `trivial` randomized).  The readings are unchanged.
* `Compose.lean`: `Readings.AdmitsIdle`, `UniformAlgo`, `uniformRun` (the old `planeUniformRun`,
  same text), `modelOfT R hidle`, `Parts.admitsIdle` (needs only `X.memory.access =
  axes.memory.access`), **`composeT axes goal X h`**.
* Checks: `assembleT_eq_modelOfT` **by `rfl`** (the idle fallback's admissibility is a proof);
  `modelOfT_congr`; **`assembleT_eq_composeT : assembleT axes goal = composeT axes goal (partsOf
  axes goal) (memoryOf_access _)`** for every axes and goal (by `readings_eq`, not `rfl`, because the
  generic axes is not a closed value).

## C3 — the generator and the proof files
* `scripts/generate_models.py`: `PLANE_SPLIT_FAMILIES` (the 5), `plane_leaf` (one value file per axis,
  a parameterised value passes its argument: `NonRigid.meaning 1`, `Limited.meaning 1`,
  `Homonymous.meaning 1`; the goal file applied to `goal_<v>`), `emit_plane_split_check`;
  `parts_<v>` and `model_<v> := Assemble.Plane.Compose.composeT axes_<v> goal_<v> parts_<v> rfl`;
  each model file imports `Plane.Core`, `Plane.Compose`, its 11 value files and its goal file (+
  `PlaneArbitraryLights` for the 4 arbitrary-light variants); the umbrellas import the core.
  Table `scripts/plane_assumption_files.json` (+`composeT`, note updated).
* **Converted: 59 of 63 `model_<v>`**, the 4 `model_<v>_program_lights` of the arbitrary-light
  gathering variants, and `model_byzantine_fsync_with_budget f` — **64 models**, each with
  `<family>.<model>_eq_assembleT : <model> = assembleT axes_<v> goal_<v> := rfl` (the budget one for
  every `f`), and **63** `parts_<v>_eq : parts_<v> = partsOf axes_<v> goal_<v> := rfl`, in the
  generated `Assemble/Plane/SplitCheckVariants.lean` (root only).  **All by `rfl`.**
* **Not converted: the 4 arbitrary-light `model_<v>`** (`two-lights`, `two-fcom-ssync`,
  `lights-ssync-selfstab`, `fcom-sequential`): they are `PlaneArbitraryLights.assembleT`, a side engine
  with its own world type (`LightWorld`) and time (`doneWithin`) on top of the old engine; it needs
  its own reading over the parts (≈ ½ session: move `LightWorld`/`lightOfNat`/`initialConf` to a small
  core file, `modelOfLights R` over `Readings` + `Parts.eventAdmitted`, `rfl` check).
* `scripts/compare_models.py`: `plane_converted` accepts exactly the changed plane model declarations,
  each only if its equality theorem is in `SplitCheckVariants.lean` and the root imports it, and the
  added `parts_<v>` only with their `parts_<v>_eq`.
* **Proof files (no statement changed):** 18 files got one line `import MobilityMatters.Assemble.Plane`
  (17 from `need_import.py`, `Variants/Gathering/TwoColourProgram` from the build; list in
  `import-added.txt`); **0 axes-naming edits** were needed (the plane lemmas never inferred `axes`
  from a world built by a converted model in a way that failed).  **1 exception, a proof body:**
  `Survey/Gathering/TwoRobotNormalised.lean`, theorems `fcomUniform_solves_program_lights` and
  `fcomUniform_coloursAt_program_lights` (2 identical sites, +10/−2 lines): `rw [fcomUniform]` unfolded
  the program with the new model's subtype (`UniformAlgo` of the parts), so `planeUniformRun_ofProgram`
  no longer matched syntactically; the rewrite now unfolds it as `show fcomUniform = (⟨…⟩ : {u // u.Admissible
  axes goal}) from rfl`.  Statements and the definition `fcomUniform` unchanged.

## Changed public statements
None of a row or a proof file.  Engine side: `Compose.Parts.readings`/`compose`/`compose_assumptions`
lost their `ev` argument (Stage B, nothing used them); `Family.Goal.Meaning` +2 fields,
`Model.Algorithm.Meaning` +1 field; `SplitCheck.readings_eq`, `assemble_eq_compose` lost the event
argument.  Moved verbatim: 30 declarations (`EventCore` 18, `Uniform` 12).

## Measurements (`measure.py` → `after-C.json`; new/changed files re-timed, 1 thread, `times.tsv`)
| | before (A) | after B | **after C** |
|---|---|---|---|
| model files with the old engine in closure | 63/63 | 63/63 | **4/63** (arbitrary-light) |
| 63 model closures, median files / lines / net CPU | 40 / 18 891 / 1.10 | 48 / 19 302 / 1.10 | 67 / **17 777 (−6 % vs A)** / **0.99** |
| 117 proof files with the old engine | 117 | 117 | **116** (`UniformCircleFormation/Reductions` freed) |
| proof closures, median | 53 / 21 875 / 1.39 | 61 / 22 286 / 1.39 | 88 / 23 834 / 1.28 |
| **rebuilt when the meaning changes** (files / CPU-min) | | | |
| scheduler `ssync` | — | 4 / 0.1 (nothing read it) | 164 / 12.3 |
| faults `crash` | — | 4 / 0.1 | **32 / 2.0** |
| body `fat` | — | 4 / 0.1 | **24 / 1.2** |
| goal gathering | — | — | 184 / 13.7 |
| `Compose` | — | 4 | 253 / 15.7 |
| core | — | 309 / 12.4 | 312 / 16.9 |
| `EventCore` / `Uniform` | — | — | 262 / 16.3 each |
| **old engine `Plane.lean`** | 258 / 12.4 | 259 / 12.4 | **137 / 12.2** |
(Raw file counts rise — one file per value; lines and net CPU of the model closures fall.  A value
file is now read by the models, so its reverse closure is the models that use it and their proofs:
`ssync` 164 because 24 variants and most gathering proofs use it.  The CPU column of Stage C uses the
re-timed new files, so totals are not strictly comparable with Stage B's.)
`check_closure --summary` (assumption library = one file): Gathering median 55 → 58, MutualVisibility
48 → 50, PatternFormation 52 → 55, Scattering 51 → 52.5, UniformCircleFormation 47 → 49; all 752 → 756
files (+4 foreign untracked), median 45 → 46.  `coupling_report --variants` closure files (median):
Gathering 189 → 228, MutualVisibility 92 → 129, PatternFormation 76 → 109, Scattering 80 → 114, UCF
81 → 116 (CPU unchanged in its table: it does not time the new files).
**Allowlist 197 → 204**: 42 raised by +3, 7 added (61–63 files: `FcomAlg5Come`, `FcomAlg5Reach`,
`NakaiLineLive`, `NakaiLineLive2`, `NakaiLineRank`, `TwoColourAwareSolves`, `TwoFcomSolves`); cause in
each line: the composed model files bring `Plane/{Compose,EventCore,Uniform}` while the proof file
still needs the old engine.  None lowered (no listed file shrank).

## What still imports the old engine `Assemble/Plane.lean`
28 files directly: the root; `Plane/{Sanity,SplitCheck}`, `PlaneAsync`, `PlaneArbitraryLights`,
`Plane/FaultGoalSanity`; 22 proof-side files (the 18 above, and 4 that imported it before).  Its
reverse closure is 137 files: the 4 arbitrary-light model files and their family umbrella, and 116
proof-side files (they use the old readings: `PlaneGoal.holdsRun`, `PlaneEventAdmitted`,
`assemble_*`, …).

## Checks (after the last change, foreground)
| check | result |
|---|---|
| `LEAN_NUM_THREADS=3 lake build MobilityMatters` | OK, 11 620 jobs (`build-C3c.log`) |
| `audit_axioms` | **66 588** theorems, 0 non-standard (HEAD 66 384, **+204**: 127 in `SplitCheckVariants`; 8 in `SplitCheck` (7 written + `PlaneInstance.initialConf.congr_simp` realised there); `Compose` 5 (`Parts.admitsIdle`, `composeT_assumptions`, 3 `uniformRun._proof_*`); `Uniform` 2 new; the Prop field `Algorithm.Meaning.holds_of_stateBlind` 1; **63** `model_<v>._proof_1` (the `rfl` argument of `composeT` in the model files, abstracted); = 206, minus 2 lazily realised lemmas no longer generated) |
| `compare_claims --rev e87ac5cd` | 1876 IDENTICAL but the 2 listed exceptions |
| `compare_models` | IDENTICAL but the 171 converted (107 earlier + 64 plane) and the 1 listed exception |
| `check_reachable` | 5 problems, all **foreign untracked**: `Dispersion/DirectedBFS`, `Exploration/DiksLower{,/Abstract,/Bridge}`, `ExplorationLuminous/DattaLower` |
| `gen.py models --check` | every generated file is up to date |
| `scripts/test_*.py` | bounds, sector, linked_source_drift OK; **ownership OK (no record needed a refresh)**; reachability fails only on the foreign files |
| `site/test_progress_snapshot.py` | OK |
| headline | **477 of 1461** (progress page built into the scratchpad) |
| `site/build_results.py` (output to the scratchpad) | every named declaration of `results_src/gathering-two-robots-ssync.md` found (`Admissible`, `PlaneFrames.holdsRun`, `assemble`, `assembleT`, `assembleT_questionT_of_question` — none moved); only "broken links" from the redirected folder; no site file written |
| `check_closure.py` | exit 0, 756 files, 204 allow-listed |
| sorry / native_decide / axiom in added text | none |

## What is left of the plane class (plan, estimate)
1. **Arbitrary lights** (½ session): `PlaneArbitraryLights` over the readings/parts as above; then 0
   model files on the old engine.
2. **Restate the proofs over the parts** (3–5 sessions): 116 proof files still need the old readings.
   Start with uniform circle formation (`Proofs`, `TeamShapes`) and scattering (2 + `TeamShapes`), the
   pattern-formation files, then mutual visibility; gathering (92 files) last, by sub-cluster (Nakai,
   FcomAlg5, TwoColour*, Heriban*).  Method as in patrolling: properties of meanings
   (`AdmitsSolo`-style), old forms derived in a per-family `Engine.lean`.  Each freed file loses 1–4
   counted files and lowers its allowlist entry.
3. The two guards (`eventGuard`, `isCrash`) become plain once the proofs no longer unfold them.
