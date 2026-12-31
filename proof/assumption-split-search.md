# The split of the geometric-search engine by assumption — report (13 Nov 2026)

Inventory (written before any change): `inventory.md`.  **Nothing committed.**  Cumulative patch:
`stage-final.patch` (tracked changes but `scratch/READY.txt`, plus the 58 new files of
`new-files.txt`); earlier stages `stage-B.patch`, `stage-C.patch`.

## 1. Inventory findings
* `Assemble/Search.lean` (3178 lines) serves 4 families, **57 variants, all plain
  `assemble axes_<v> familyGoal`** (`assemblePatrol` for patrolling): evacuation 43, linear-search 7,
  patrolling 4, chauffeuring 3.  Every variant could be converted.
* `Assemble/MovingTarget.lean` (family `moving-target-search`, 28 variants) is an **independent
  engine** (own axes, instances, strategies); it borrowed only `Communication`, `Learns`, `rayPoint`,
  `starPlane`, `dist_line` from the search engine → **decoupled**, not split.
* The hand-written per-variant models (`Survey/EvacuationDisk/*`, `LinearSearchVariants/*`,
  `EvacuationPolygons/*`) are independent paper models, not engine variants; untouched.  The engine
  imported three hand-written model files; its core needs only five points of `EvacuationPolygons`.
* Axes read: communication, faults, speeds, algorithm (model `search-in-geometric-domains`); domain,
  exits, goal, robots (families), movement (patrolling, read by all); fault budget (a parameter, not an
  assumption); the family.  The engine reads **pairs**: faults × communication (news), speeds ×
  domain × goal (speed profile), exits × domain (exits on the domain), domain × movement, family × goal
  × randomness (tasks), family × goal × domain × speeds (deadline), family × domain × speeds (measure);
  and three **guards** (`goal = .weighted →`, `randomness = .deterministic →`, `speeds = .equal →`).
* Nothing in the engine reads the claims (only `Assemble/Search/DiskTwoWireless.lean`, already split).
* **The decisive fact: 82 proof files reach the class; 72 use engine internals heavily** and reach the
  models by **definitional unfolding** (`change RNeeds Models.model_<v> …`, anonymous constructors
  checked against `WellFormed axes_<v>`/`Admissible axes_<v>`, positional projections `hw.2.2.1`);
  26 are generic in `axes : SearchAxes`.  Restating them all is far beyond one session.

## 2. Design (what made it possible in one session)
* **Definitional equality, not just provable equality.**  The composed model of every variant is
  **definitionally** the old one (`model_<v> = assemble axes_<v> familyGoal := rfl`, 57 theorems, a few
  ms each), so the analysis-heavy proof files compile against the new models with no change of
  mathematics.  The matter trick (a flat record of readings) is used: `Compose.modelOf asm R` builds the
  model from `Readings` (well-formed, admissible, task, solves, measure); the old `assemble`/
  `assemblePatrol` are `modelOf` at the old readings **by `rfl`** (`SplitCheck.assemble_eq_modelOf`,
  `assemblePatrol_eq_modelOf`); the readings of the parts are written in the old engine's order and
  nesting, each conjunct being the meaning of the axis the old engine read there.
* **Interactions without matching on values:** a meaning takes the meanings it interacts with as
  arguments (faults' `newsReaches` takes the communication's learning relation; exits' `ok` takes the
  domain's `exitOn`; speeds' `profile` takes the domain's `speedRange`, which takes the goal's
  `everyRobot`; movement's `constrain` takes the domain's `closedFence`; the goal's `task`/`within` take
  the algorithm meaning (`read`: deterministic or per-outcome), its `deadline`/`measure` take domain
  and speeds, read through four Boolean properties of the domain (`line`, `rays`, `boundaryStart`,
  `closedFence`) and one of the speeds (`distinct`)).  The patrolling start is the goal's `startOk`.
* **The three guards stay guards** (`Speeds.*.nominal`, `Algorithm.*.ignoresCoins`, `Goal.*.weightOk`
  state the old proposition at their own value, e.g. `Speeds.distinct = .equal → …`), because `True`
  is not definitionally `Speeds.distinct = .equal → …` and plain meanings would break the 72 proof files
  (the graph-robot stage 2 removed such guards only after restating its proofs).  Each value file
  proves the **plain reading** (`nominal_iff`, `ignoresCoins_iff`, `weightOk_iff`).  This is the one
  compromise of the split; it disappears when the proofs are restated.

## 3. What was done
* **Core** `Assemble/Search/Core.lean`: 53 declarations moved verbatim (value types, ids, levels,
  families, goal record, `SearchAxes`, defaults, `axesToAssumptions`, geometry, instance, distribution,
  strategy, `Found`, `SameShape(UpToFaults)`, `faultyRobots`, `startOffsetOf`, `searchParam`,
  `evacuationGoal`, `linearSearchGoal`, `dist_line`); **tasks** `Tasks.lean` (12 verbatim);
  `Learns` (+2) and `CrashFaultsOf`/`ByzantineFaultsOf` (+2) verbatim into the communication / fault
  axis files; the five polygon points verbatim from `Survey/EvacuationPolygons.lean` to
  `Search/PolygonPoints.lean`.  77 moves, full names kept (audit).  `-- assembles:` tags stay in the
  old engine (site pages unchanged).
* **Assumption files** (`Assemble/Search/Assumptions/`): axes `Model/{Communication,Faults,Speeds,
  Algorithm}`, `Family/{Domain,Exits,Robots}` (shared by the families that record them),
  `Family/Patrolling/Movement`, `Goal`; 30 value files; 9 goal files (`Family/Evacuation/Goal/{All,Queen,
  Fetch,Weighted,Search}`, `Family/LinearSearch/Goal/{Search,Evacuation}`, `Family/{Patrolling,
  Chauffeuring}/Goal`) and the two family measures.  Value files import only their axis file.
  Properties for generic lemmas: `Communication.AtMostWireless`, `Faults.SameStart/SameSpeeds`,
  `Speeds.AdmitsUnit`, `Algorithm.AdmitsCoinFree`, `Domain.StartIn/UnitInRange`,
  `Robots.Positive`, `Goal.AcceptsCommonStart` (lemmas proved for the values the proofs need).
  Table: `scripts/search_assumption_files.json`; `value-table.md` (39 rows).
* **Assembler** `Compose.lean` (`Parts`, `Readings`, `WellFormed`, `CommOk`, `Admissible`,
  `withDeadline`, `Parts.readings`, `modelOf`, `assemble axes goal P`): matches on no value.
* **Generator**: `SEARCH_SPLIT_FAMILIES` (the 4 families); model files import core + `Compose` + own
  value files + goal file; `parts_<v>`; `Common.lean`/umbrella import the core; generated
  `Assemble/Search/SplitCheckVariants.lean` (`parts_<v>_eq` and `model_<v>_eq_assemble`, **all `rfl`**).
  `compare_models.py` accepts the search conversions.
* **Checks** `SplitCheck.lean`: every value = the old reading (`rfl`); old builders = `modelOf` at old
  readings (`rfl`); `partsOf` (the parts of old values); **generic theorems for every axes**:
  `wellFormed_eq`, `admissible_eq`, `patrolAdmissible_eq`, `task_eq`, `solves_eq`, `measure_eq`,
  `readings_eq`, **`assemble_eq_compose`** (every axes, every recorded goal of evacuation /
  linear-search / chauffeuring), **`assemblePatrol_eq_compose`** (every axes with goal `all`),
  `*_eq_recorded`, `patrolAdmissible_eq_recorded` (every axes, any goal value).
* **Moving target**: `Assemble/MovingTarget.lean` imports core + communication axis; 7 of its 10 proof
  files left the old engine (the other 3 import old-engine proof files `EvacuationRows/LineSRLower`,
  `LinearSearch/RaysLower`).  `MovingTargetSearch/Proofs.lean` imports `Survey/LinearSearch` (the
  doubling zigzag), which it reached through the engine before.
* **Proofs, family patrolling end to end**: `Circle`, `CircleLower`, `CircleCyclic`, `SegmentSweep`,
  `SegmentPartition` restated over the parts (`HaeuplerLower` unchanged); **none imports the old engine**.
  Reference file `Survey/Patrolling/Engine.lean` (root only): the old form of each restated lemma,
  derived from the new one.
* **Proofs of evacuation and linear-search: left on the old engine (reason: §1, 72 files of real
  analysis).**  They compile against the converted models by definitional equality; changes needed
  (46 non-patrolling proof files, +159 / −108 lines, 118 hunks, of which 33 are the import line):
  33 files get `import MobilityMatters.Assemble.Search` (they reached it only through the model
  files); about 85 small edits where an old lemma inferred `axes` from the model's type, now named
  explicitly (`idleStrategy_admissible (axes := Models.axes_<v>)`, `have hadmOld : Admissible
  Models.axes_<v> A.val := A.property`, `WellFormed.speedProfile (axes := …) w.2`, …); 2 `simpa
  [model_circle, assemblePatrol, …]` → `exact` (then restated); one `change (idleStrategy _)…` →
  `exact SearchDistribution.expect_const _ _`.  No statement of these files changed (audit).

Converted: **57/57 models** (4 families).  Decoupled: moving-target-search (28 models, own engine).
Proofs restated: patrolling (6 files).  Left on the old form: the proofs of evacuation (61 files) and
linear-search (17), and 3 moving-target proof files that import them.

## 4. Changed public statements (audit `statement-audit.txt`, `decls.py`)
0 removed, 77 moved verbatim, 326 added, **27 changed; no row theorem changed** (`compare_claims`
IDENTICAL; every `obligation_*`/`lb_*` row statement textually identical).  Of the 27: **7 definitions
changed body only, type unchanged** (`WirelessLower.minusWorld` [parser attribution of the next
theorem's one-line edit], `LineF2FLower.runsOf`, `LineRows.stoppedDoublingF2F/Wireless`,
`TwoSpeedsBampas.bampasEvacAlgo`, `Circle.cyclicAlg/cyclicAlgTwoWay`, `SegmentSweep.sweepAlg`).
**20 patrolling helper statements changed**, each old form derived in `Survey/Patrolling/Engine.lean`
as `old_<name>`:

| declaration | old | new |
|---|---|---|
| `Circle.circle_domain`, `speeds_pos` | `{axes}` with `axes.domain = .circle` / `axes.speeds = .distinct`, `WellFormed axes w` | `{P : Compose.Parts}` with `P.domain = Domain.Circle.meaning` / `P.speeds = Speeds.Distinct.meaning`, `Compose.WellFormed P w` |
| `Circle.cyclic_admissible` | `(axes)` robots any, faults none, randomness deterministic (unused), speeds distinct, domain circle → `Admissible axes cyclicStrategy` (common start) | `(P)` robots `Any`, faults `None`, **`AdmitsCoinFree`** (every algorithm value), speeds `Distinct`, domain `Circle`, **`AcceptsCommonStart`** (every goal) → `Compose.Admissible P cyclicStrategy` — more general (any randomness value, any goal incl. the patrolling start) |
| `cyclic_admissible_circle/_two_way` | `Admissible axes_circle(_two_way) cyclicStrategy` (common start) | `Compose.Admissible parts_circle(_two_way) cyclicStrategy` (the model's, patrolling start) |
| `unitWorld_wellFormed_circle/_two_way`, `circle_movement_idle`, `CircleCyclic.unitWorldK_wellFormed`, `SegmentSweep.segment_domain/segment_speeds_pos/unitSegment_wellFormed`, `SegmentPartition.unitSegmentK_wellFormed` | over `WellFormed axes_<v>` | over `Compose.WellFormed parts_<v>` (definitionally the same; old = new term) |
| `CircleLower.lower_of_solves` | `(axes)` domain circle, speeds distinct, `PatrolAdmissible axes alg`, `WellFormed axes w` | `(P)` domain `Circle`, speeds `Distinct`, `Compose.Admissible P alg`, `Compose.WellFormed P w` (any goal) |
| `CircleCyclic.startup_lower`, `startup_gap_equal_speeds` | `(hadm : Admissible axes_circle alg)`, `WellFormed axes_circle w` | the two conjuncts used: `hstart0 : ∀ w, WellFormed → commonStart alg w`, `hspeed : ∀ w, WellFormed → speeds.ok alg w` (over `parts_circle`) — weaker hypothesis, stronger theorem |
| `CircleCyclic.cyclicK_patrolAdmissible`, `SegmentPartition.part_patrolAdmissible` | `PatrolAdmissible axes_circle/axes_segment …` | `Compose.Admissible parts_circle/parts_segment …` (definitionally the same) |
| `SegmentSweep.sweep_admissible` | `Admissible axes_segment sweepStrategy` (common start) | `Compose.Admissible parts_segment sweepStrategy` (the model's) + **new** `sweep_start` (the common start), from which the old form is rebuilt |

Derivations: generic ones through `SplitCheck.{wellFormed,admissible,patrolAdmissible}_eq_recorded`
(every axes, any goal value: `recordedFamily` picks a family that records it) and the value lemmas;
the per-variant ones are the new term (definitional equality).  **Nothing weakened.**
Added (written): 239 theorems (114 generated equalities, 72 `SplitCheck`, 32 assumption-file
lemmas, 19 `old_*`, `sweep_start`, `Compose.assemble_assumptions`), 74 defs, 2 abbrevs, 11 structures.

## 5. Axis/value → file
`value-table.md` (generated from `scripts/search_assumption_files.json`).  Summary:
communication f2f/sr/wireless, faults none/crash/byzantine, speeds equal/distinct, algorithm
deterministic/randomized → `Assumptions/Model/<Axis>/<Value>.lean`; domain (11 values), exits
one/two/any, robots any/one/two/three → `Assumptions/Family/<Axis>/<Value>.lean` (shared; the pages of
every family that records the value are listed); movement one-way/two-way →
`Assumptions/Family/Patrolling/Movement/<Value>.lean`; goals → `Assumptions/Family/Evacuation/Goal/<V>`,
`Family/LinearSearch/Goal/<V>`, `Family/{Patrolling,Chauffeuring}/Goal.lean`.

## 6. Measurements (`measure.py`; CPU per file re-timed with one thread for the 128 new/changed files: `times.tsv`; "net" = CPU − 3.7 s per file)
| set | before | after |
|---|---|---|
| model files with the old engine in their closure | 85 / 85 | **0 / 85** |
| 57 search model closures, median | 27 files / 10 103 lines / net 0.78 min | 45 files / **5 166 lines (−49 %)** / net **0.56** |
| 28 moving-target model closures, median | 28 / 10 653 / net 0.82 | 24 / **4 365 (−59 %)** / net 0.38 |
| proof files with the old engine in their closure | 82 / 82 | **70 / 83** (patrolling 6 and moving-target 7 freed; +1 = `Patrolling/Engine.lean`) |
| patrolling proofs (6) | 33–35 files / 10 851–12 346 lines / net 0.83–0.96 | 51–55 / **6 859–7 884 (−35 to −40 %)** / net **0.64–0.77** |
| moving-target proofs freed (6 of 7 measured) | 96–105 / 15 602–19 421 / net 1.09–1.88 | 95–104 / **11 051–14 870 (−24 to −29 %)** / net **0.80–1.59** |
| 67 evacuation/linear-search proofs (still on the old engine), median | 54 / 14 527 / net 1.22 | 82 / 15 699 (+8 %) / net 1.50 |

Raw file counts rise (one file per assumption); lines and net CPU fall wherever the old engine leaves.
Proof files still on the old engine pay for the new small files (+4 counted files each).
**Files rebuilt when one meaning changes** (files / CPU-min): **old engine `Search.lean` 276 / 15.7 →
87 / 13.3** (only its own proofs remain); communication `f2f` 131 / 13.3; faults `crash` 55 / 7.3; domain
`disk` 79 / 5.2; speeds `distinct` 77 / 8.4; goal evacuation `all` 127 / 11.7; axis file `Faults` 215 /
18.4; assembler `Compose` 200 / 16.1; **core 332 / 23.6** (it sits under every model and every proof of
the class, as the old engine did, plus moving target); `MovingTarget` 76 / 4.7 (unchanged).
`coupling_report --variants` (statement change / model change / closure files·CPU, median): Chauffeuring
8/8 · 5→6 · 37/1.8 → 55/**1.2**; Evacuation 14/44 · 15→16 · 29/1.3 → 47/**0.6**; LinearSearch 15/36 ·
32→33 · 182/7.8 → 219/7.8; Patrolling 11→12/14→15 · 8→10 · 36/1.8 → 99/2.1; MovingTargetSearch
unchanged 22 · 20 · 168 → 203/5.3.  `check_closure --summary`: all 749 → 750 files, median 44 → 45,
p90 78; Patrolling median 34 → 35; EvacuationRows 56.5 → 60.5; MovingTargetSearch 104 → 102.
**Allowlist 189 → 195 entries**: 26 raised by +4 and 6 added (61–64 files), all proof files that stay on
the old engine (cause annotated in each line: the split core/assumption group, `Tasks`, `Compose`,
`PolygonPoints` enter their closure); 7 lowered (`Open` 102 → 101, six moving-target files −2).

## 7. What still imports the old engine
`Assemble/Search.lean` (reference) is imported directly by 40 files: the root, `Assemble/Search/
{DiskTwoWireless,SplitCheck}.lean`, 23 `Survey/EvacuationRows/*`, 10 `Survey/LinearSearch/*`, and the
bridges `EvacuationDiskSector/Assembled`, `EvacuationDiskThreeSector/…`, `EvacuationDiskThreeWireless/
Assembled`, `EvacuationLineNative/…`; reverse closure 87 files (276 before).  No model file of the class.

## 8. Checks (after the last change, foreground)
| check | result |
|---|---|
| `LEAN_NUM_THREADS=3 lake build MobilityMatters` | OK (exit 0) |
| `audit_axioms` | **66 262** theorems, 0 non-standard (HEAD 66 037; +225 = +239 written [§4] + 33 auto-lemmas of the 11 new structures (`mk.injEq`, `mk.inj`, `mk.sizeOf_spec`) − 47 lazily realised equation lemmas no longer generated: the restated patrolling proofs no longer unfold the old engine's `TaskWithin`, `taskDeadline`, `withMovement`, `DomainOk`, `SpeedProfile`, `ExitsOk`, `assemblePatrol`, … by `simp`, net of the new ones such as `parts_circle.eq_1`) |
| `compare_claims --rev e87ac5cd` | 1876 IDENTICAL |
| `compare_models` | exit 0: identical but the **107** converted (50 earlier + 57 search), each with its equality |
| `check_reachable` | 0 problems |
| `gen.py models --check` | every generated file is up to date |
| `scripts/test_*.py` | bounds, sector, linked_source_drift, reachability OK; ownership OK **after the review (§9)** |
| `site/test_progress_snapshot.py` | 36 OK |
| headline | **477 of 1461** (progress page built into the scratchpad; no site file written) |
| `site/build_results.py` (output redirected to the scratchpad) | every named declaration found (no reference moved; `results_src` unchanged); only "broken links" from the redirected folder |
| `check_closure.py` | exit 0, 750 files, 195 allow-listed |
| sorry / native_decide / axiom in added text | none |

## 9. Ownership review
`test_ownership_obligation_links.py` failed with 8 stale records (`wireless-line-opposite-direction-upper`,
`disk-three-wireless-a3-upper`, `disk-three-face-to-face-sector-upper`,
`face-to-face-line-evacuation-doubling-upper`, `wireless-line-evacuation-ratio-three-obstruction`,
`linear-search-line-assembled-upper/lower-formal-model`, `disk-two-wireless-theorem4-lower`), through
`Assemble/Search.lean`, `LinearSearch/{Proofs,Models/Line,Models/Common}.lean` and four bridge files.
Review: none of their 153 owned names is among the changed or moved declarations; the evidence files
changed by verbatim moves (full names kept), by the generated models composed from their files (each
equal to the old by `rfl`, `SplitCheckVariants`), and by an import line or a one-line `have`.
Decision **(a)**: hashes refreshed in place (`ownership_apply.py`; before: `*.pre-review.json`).  After:
`build_work_registry.py --check-ownership` → `stale_ownership_evidence: []`; the test passes.
`data/work-registry.json` not edited.

## 10. Lessons for the plane (4–6 sessions) and graph-agent (4–6) engines
* **Count proof files and how they reach the models first.**  Here 72 files reached the models by
  definitional unfolding; preserving *definitional* equality (readings in the old order and nesting,
  interaction by passing meanings as arguments, guards kept as guards) converted all 57 models in one
  session with no change of mathematics.  Plain meanings would have forced restating 72 files.
* **Implicit `axes` inferred from the model's type** is the main breakage: old lemmas `{axes}` stated
  over `WellFormed axes`/`Admissible axes` cannot be unified against a parts-based world.  Budget a
  build–fix loop (here 9 builds, ~85 small edits, mechanical: `fix_sites.py`).  The plane engine's
  proofs will hit the same; a script that names the variant's axes at the error sites pays.
* **Imports through models**: proof files that reached the engine only through model files lose it;
  compute the files that use engine-only names (`need_import.py`) before the first build.
* Generic `SplitCheck` theorems are cheap with `cases` on closed values (hundreds of `rfl` cases in
  seconds); a `Recorded family goal` predicate keeps the generic theorems honest about junk combinations.
* Raw closures grow (one file per assumption) while lines and net CPU fall; proof files left on the old
  engine pay +3–4 counted files — the allowlist needs a stated cause for each.
* Order of work for the remaining engines: inventory → readings/Compose with `rfl` per variant →
  regenerate models → fix proofs by naming axes → restate one family's proofs with properties
  (`AcceptsCommonStart`, `AdmitsCoinFree` style) and a reference file of `old_*` derivations.
