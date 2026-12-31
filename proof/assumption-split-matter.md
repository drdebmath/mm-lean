# The split of the programmable-matter engine by assumption — report (13 Nov 2026)

Inventory (written before any change): `inventory.md`.  **Nothing committed.**  Cumulative patch:
`stage-final.patch` (tracked changes but `scratch/READY.txt`, plus the 62 new files of `new-files.txt`).

## 1. Inventory findings
* `Assemble/Matter.lean` (2351 lines) + `Assemble/MatterTeam.lean` (198, a team-from-instance
  wrapper, **not** a paper model) serve 12 families, **31 variants, all `assembleT axes familyGoal`**.
  No side engine or paper model: every variant could be converted, none needed only decoupling.
  Besides the ten amoebot families the engine serves `centralised-transformations` (its own model)
  and `hybrid-shape-formation`; both converted too.
* Axes read: orientation, scheduler, memory, shape, connectivity (model `programmable-matter`);
  activation (`scattering-amoebots`, but read by every amoebot family), movement
  (`leader-election-amoebots`, read by all), space (only via the hybrid input), mechanism (only the
  centralised model); the family (task, task-at-step, input).  `algorithm` is recorded but **not
  read** (no coins); `communication` not in the engine; fault budget always 0 (model class fault-free).
* Nothing in the engine or the models reads the claims (the `AssumptionChecks`, `Models/Assumptions/*`,
  `HybridShapeFormation/Goal.lean`, `GoalChecks`, `TeamShapes` rows do).
* Only **two** proof files reach the models (`LeaderElectionAmoebots/Proofs.lean`, `TeamShapes.lean`);
  both are generic in `axes` with value hypotheses (`scheduler = strong ∨ sequential`, …) and by
  `cases` on orientation/shape/connectivity.

## 2. What was done
* **Core** `Assemble/Matter/Core.lean` (value types, ids, `AtlasAxis`, `MatterAxes`, families,
  goal record, `axesToAssumptions`, the 4 goal constants), **axis-free base** `Amoebot/Base.lean`,
  the weak scheduler's bridge `Assumptions/Model/Scheduler/Weak/Async.lean`, `Centralised/Base.lean`,
  three family tasks into their goal files: **79 declarations moved verbatim** (full names kept).
  The `-- assembles:`/`-- atlas:` tags stay in the old engine (site pages unchanged).
* **Assumption files** (plain meanings, properties of meanings for generic lemmas):
  `Assumptions/Model/{Orientation,Scheduler,Memory,Algorithm,Shape,Connectivity}`,
  `Assumptions/Family/{ScatteringAmoebots/Activation,LeaderElectionAmoebots/Movement,HybridShapeFormation/Space,CentralisedTransformations/Mechanism}`,
  one file per value, each importing only its axis file; cross-value inclusions in one
  `Inclusions.lean` per axis (imported by the root only); `Assumptions/Goal.lean` + 11 family goals
  (the hybrid goal takes the space's meaning).  Properties: `Orientation.AdmitsAligned/OfChirality`,
  `Scheduler.Atomic/AdmitsFairTraces` (+ field `atomic : Bool`, read by event-driven activation),
  `Activation.Plain/KeepsAtomic`, `Memory.AdmitsEvery`, `Shape.Connected/OfConnected`,
  `Connectivity.OfStays`, `Movement.Free/Pins`.
* **Assemblers** (no match on any value): `Amoebot.lean` (`Parts` → `Readings` → `modelOf`,
  `modelTOf`, `restrictedOf`; `assembleT axes goal P`; leader election is restricted to input `True`),
  `Centralised.lean`.
* **Table** `scripts/matter_assumption_files.json` (23 values, 11 goals, survey pages, `not_read`).
* **Generator**: `MATTER_SPLIT_FAMILIES` (all 12); model files import core + assembler + own value
  files + goal; `parts_<v>`; family `Common.lean`/umbrella import the core; generated
  `Assemble/Matter/SplitCheckVariants.lean`.  `compare_models.py` accepts the matter conversions
  (and `model_<v>_teamAt`, whose statement is unchanged; only its proof names the new assembler).
* **Checks** `Assemble/Matter/SplitCheck.lean`: each value = old reading (`rfl`; memory and the hybrid
  input by extensionality); old `amoebaModel/amoebaModelT/restrictedAmoebaModelT` = new builders at
  the old readings (**`rfl`**); `oldReadings_eq`; **generic** `assembleT_eq_amoebot`,
  `assembleT_eq_amoebot_leaderElection`, `assembleT_eq_centralised` (every axes, every family).
  Per variant: `parts_<v>_eq` (`rfl`) and `model_<v>_eq_assemble` (rewrite with the generic theorem,
  then `rfl`): **31 proved, none plain `rfl`**.
* **Proofs**: `Proofs.lean` and `TeamShapes.lean` restated over `Amoebot.Parts`; neither needs the
  old engine.  New reference file `Survey/LeaderElectionAmoebots/Proofs/Engine.lean` (root only):
  the statements that name the old engine moved verbatim and the old form of every restated lemma.

Converted: 31/31.  Decoupled only: none.  Left on the old form: nothing in this class.

## 3. Axis/value → file
See `value-table.md` (34 rows; generated from the JSON).  Summary: orientation none/chirality/
direction/full, scheduler weak/strong/sequential, memory oblivious/constant, shape holes/
simply-connected, connectivity connected/may-disconnect → `Assumptions/Model/<Axis>/<Value>.lean`;
activation adversarial/event-driven, movement stationary/moving, space 3d/2d, mechanism
rotation/sliding → `Assumptions/Family/<Family>/<Axis>/<Value>.lean`; algorithm deterministic/
randomized → `Assumptions/Model/Algorithm/*` (not read by any model); goals →
`Assumptions/Goal/<Family>.lean`.

## 4. Changed public statements (audit `statement-audit.txt`, `decls.py`)
0 removed, 88 moved verbatim, 214 added, **15 changed; no row theorem changed** (the 6 `TeamShapes`
rows and the 6 `_fixed` rows are textually identical; the `_fixed` rows moved to `Proofs/Engine.lean`).
Every changed one has its old statement derived in `Proofs/Engine.lean` as `old_<name>`:

| declaration | old | new |
|---|---|---|
| `Proofs.twoProgram_solves`, `twoProgram_timeBound` | `(axes)` with `scheduler = strong ∨ sequential`, `activation = adversarial`, `movement = moving`; `MatterGoal.solves/MatterTimeBound axes leaderElectionGoal …` | `(P : Amoebot.Parts)` with `Atomic`, `Plain`, `Free`, `AdmitsAligned`, `OfStays`, `P.goal = LeaderElection.meaning`; `P.readings.solves/TimeBound …` (the last three held for every old value or were fixed by `leaderElectionGoal`) |
| `twoProgram_admissible`, def `twoAlgorithm` | `axes.memory = .constant`; `MatterAlgorithm axes` | `P.memory.AdmitsEvery`; `Amoebot.AlgoOf P.readings` |
| `claim_twoAlgorithm`, `timeHolds_bigO_size`, `twoAlgorithm_team` | over `amoebaModel axes leaderElectionGoal`, `hholes : shape = .holes` | over `Amoebot.model axes goal P`, `OfConnected` + `Connected` |
| `twoAlgorithm_solves_pair`, `ownProgram_solves_asym` | over the old model at `axes_<v>` | over `parts_<v>` |
| `not_solves_pair_weak` | `scheduler = weak`, `activation = adversarial`, `orientation = chirality ∨ none`, `movement = stationary` | `AdmitsFairTraces`, `Plain`, `OfChirality`, `Pins`, goal |
| `TeamShapes.claim_exact_of_algorithm`, `claim_exact_size_of_algorithm`, `questionOn_exact_transfer` | over `amoebaModelT/amoebaModel axes goal` | over `Amoebot.modelT/model axes goal P` |
| `two_particle_claimT`, `two_particle_size_claimT` | over `amoebaModelT axes leaderElectionGoal` | over `Amoebot.assembleT axes goal P` + properties |

Derivations: through `SplitCheck` (`solves_eq`, `timeBound_eq`, `amoebaModel_eq_model`,
`amoebaModelT_eq_modelT`, `admissible_eq`, and `<axis>Of_<property>`: every old value has the
property), except `old_claim_exact_of_algorithm`/`_size_`, which read no assumption and keep their
old proof text.  Nothing weakened: every property used holds for every value the old lemma allowed.
Added: `sequential_of_env`, `questionOn_pair_weak`, `questionOn_exact_transfer_assembled`.

## 5. Measurements (`measure.py`; CPU per file re-timed with one thread: `times-before.tsv`, `times.tsv`)
| set | before | after |
|---|---|---|
| 31 model files with old engine in closure | 31 | **0** |
| model closure, median | 41 files / 16 062 lines / 3.0 min (net 0.50) | 52 files / **10 769 lines (−33 %)** / 3.8 min (net 0.64); range 6 602–11 226 lines |
| `Proofs` | 45 / 17 603 / 3.4 (0.61), old engine | 61 / 12 933 / 4.6 (0.83), **no old engine** |
| `TeamShapes` | 48 / 17 919 / 3.6 (0.64), old engine | 64 / 13 280 / 4.8 (0.86), **no old engine** |
| `Proofs/Engine` (new reference) | — | 101 / 20 773 / 7.7, old engine |

Lines fall by a third (the engine and the six other families' goal files leave each closure); CPU
rises slightly because each closure has ~11 more small files, each with ~3.7 s load overhead.
Files rebuilt by a change (files / CPU-min): **old engine `Matter` 96 / 4.6 → 11 / 0.5**,
`MatterTeam` 91 / 4.5 → 6 / 0.5; after: scheduler `weak` 36 / 2.0, `strong` 31 / 1.7, orientation
`chirality` 28 / 1.6, memory `constant` 55 / 2.8, shape `simply-connected` 23 / 1.2, activation
`event-driven` 9 / 0.6, movement `stationary` 23 / 1.3, goal leader election 35 / 1.8, axis
`Scheduler` 85 / 4.4, assembler `Amoebot` 77 / 3.7, base 125 / 7.1, **core 157 / 9.3** (it sits under
every model of the class, as the old engine did, plus the new files).
`coupling_report --variants`: model change 5 → 6, closure median e.g. AlignmentAmoebots 44 / 2.4 →
55 / 1.6, LeaderElectionAmoebots 55 / 2.4 → 67 / 1.6 (the report counts each assumption file).
`check_closure --summary`: all 746 → 749 files, median 44, p90 78 (unchanged); no matter file on
the allowlist, none touches the class: **allowlist unchanged (189)**.

## 6. What still imports the old engine
`Assemble/Matter.lean` and `MatterTeam.lean` (kept as references) are imported by: the root,
`Assemble/Matter/SplitCheck.lean` (→ `SplitCheckVariants`, `Proofs/Engine`), and the four
`Survey/{CentralisedTransformations,LeaderElectionAmoebots,ScatteringAmoebots,ShapeFormationAmoebots}/AssumptionChecks.lean`
(the old engine's example axes against the claims).  No model or proof of the class.

## 7. Checks (after the last change, foreground)
| check | result |
|---|---|
| `LEAN_NUM_THREADS=3 lake build MobilityMatters` | OK, 11 507 jobs |
| `audit_axioms` | **65 901** theorems, 0 non-standard (HEAD 65 687; +214 = 170 new written theorems [62 generated per-variant equalities, 47 `SplitCheck`, 31 assumption-file lemmas, 14 `old_*`, 13 assemblers, 3 proof files] + 42 auto-lemmas of the 14 new structures + 2 compiler auxiliaries) |
| `compare_claims --rev e87ac5cd` | 1876 IDENTICAL |
| `compare_models` | exit 0: identical but the 50 converted (19 graph-robot + 31 matter), each with its equality; 31 teamAt proofs, statements unchanged |
| `check_reachable` | 2 problems, **both foreign**: untracked `Survey/Dispersion/DirectedDFS.lean` (16:45) and `Survey/GatheringObliviousGraphs/HypercubeUnsolvable.lean` (17:04), created by another lane during this session; none from this work |
| `gen.py models --check` | up to date |
| `scripts/test_*.py` | bounds, sector, linked_source_drift, ownership OK (no ownership record pins a matter file; no review needed); reachability FAIL only on the two foreign files |
| `site/test_progress_snapshot.py` | 36 OK |
| headline | **478** of 1461 — identical to a clean worktree of HEAD (every family's counts equal); the brief's 477 does not match HEAD today; no input changed by this work |
| `check_closure.py` | exit 0, 749 files, 189 allow-listed |
| sorry / native_decide / axiom in added text | none |

Also seen: another lane modified `site/results/*` and added `site/results_src/gathering-two-robots-ssync.md`; not touched.

## 8. Lessons for the remaining engines
* The inventory again paid: the "engine" was one wrapper, and only 2 proof files reached it — the
  class took one session.  Count proof files reaching each engine before estimating.
* **Readings layer**: building the model from a flat record of readings made the old models equal
  to the new builders by `rfl` and reduced the equality to an equality of readings — a pattern
  worth reusing for Plane and GraphAgents (where meanings interact): define the old engine's
  readings, prove `oldReadings_eq` per component, then one generic theorem for every axes.
* Value files must not import sibling values (inclusion lemmas go to `Inclusions.lean`).
* A value read by a family it does not belong to (activation, movement) makes every variant import
  another family's assumption file; acceptable, but the hierarchy should record "read by".
* More files per closure raise CPU slightly while lines fall; measure net CPU and lines, not files.
Revised estimates: **Plane 4–6** sessions (paper side-engines to inventory first; view depends on
several axes), **GraphAgents 4–6** (many proofs vary axes; use readings + properties from the start),
**Search 2–3**.
