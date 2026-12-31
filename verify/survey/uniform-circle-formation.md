# `uniform-circle-formation` — the model, and the status of the family's obligations

**11 November 2026 (plane ASYNC runs are event runs; user decision, clean start).** The runs
of the `async` scheduler of the plane assembler (`Assemble/Plane.lean`) are now the **event
runs** of `Assemble/PlaneEventModel.lean`: separate *Look*, *Compute* (with the start of the
*Move*), progress and end-of-*Move* events, so that a robot may move on a **stale** snapshot and
is seen while it moves; every robot starts waiting; the adversary chooses the interleaving, the
frames at every *Look* and the stopping points; fairness is that every correct robot completes
infinitely many cycles; the goal is read at every event time and the epochs are those of the
event run (`PlaneAxes.EventAsync`, `PlaneEventSolves`, `PlaneEventTimeBound`). FSYNC, SSYNC and
the sequential scheduler are unchanged, and so are the generator and the obligation names.
Lower bounds witnessed by fair round runs transfer (`Assemble.Plane.assemble_solves_holds_round`:
a round run is an event run, and the goals are closed under reading the run at the times `3kt`).
The qualifier "(SSYNC SEMANTICS)" no longer applies to any plane row: a row proved over the event
runs is a real ASYNC result, and a row whose proof was a round proof is back to STATED ONLY, the
old theorem kept under a `…_ssync` name for the **atomic-round reading** of ASYNC
(`PlaneAxes.atomic`, the semantics before this date). Record: `proof/plane-async-migration.md`.
Open sub-decisions, recorded as notes (no status depends on them): (1) **`δ` known** — the
generated non-rigid models fix `δ = 1` and programs never read it, while some sources (Flocchini
et al. 2016, Algorithm 3) need `δ` known under non-rigid ASYNC; (2) **crash faults** — the event
model reads a crash as a robot with no event after its crash time (correct robots fair);
Byzantine ASYNC robots are not modelled (no generated variant has them).

No status change: every ASYNC row of the family was STATED ONLY. The degenerate team-2 lemmas
(`Proofs.idle_two_solves`, `idle_two_time`) hold under the event semantics (event case and
event time bound `idle_two_eventTimeBound_all`).

**Family:** `uniform-circle-formation` — 6 variants, **22** generated obligations
(`data/problems/pattern-formation/uniform-circle-formation.json`; the obligations are the
`Claims.uniform_circle_formation.obligation_…` and `…open_…` definitions of
`MobilityMatters/Formalization/Claims.lean`, namespace `uniform_circle_formation`: 19
`obligation_…` rows and 3 `open_…` rows — see the count in §6).

**5 November 2026 (the family gets a model).** The plane assembler
(`MobilityMatters/Assemble/Plane.lean`) has a fourth family, `PlaneFamily.uniformCircle`, with
the goal `uniformCircleGoal`: the robots reach the vertices of a regular `n`-gon, one robot on
each vertex, and stay there (`Survey.UniformCircleFormation.Goal`, i.e. `Specs.FormsRegularPolygon`),
read from a round as `Survey.UniformCircleFormation.FinishedAt`; the robots of an instance start
on **distinct** points ([Flocchini2017Uniform] §2, "they must be `n` distinct locations").
`scripts/generate_models.py` routes the family (`FAMILIES`, `PLANE_SKIP`,
`PLANE_RECORDED_FAMILIES`, and the goal branch of `emit_plane_family`), and
`MobilityMatters/Survey/UniformCircleFormation/Models.lean` (generated) has a model for **all
six** variants, each with `model_<variant>_assumptions` (by `decide`).  The proofs are in
`MobilityMatters/Survey/UniformCircleFormation/Proofs.lean`.

**6 November 2026 (team from the instance).** The six generated models now use
`Plane.assembleT`: a single index-free program runs on the instance's team, and each
`model_<variant>_teamAt` records that equality. The axes, goal, distinct-start condition,
team `n ≥ 3`, and assumption checks are unchanged. Generated `ClaimT`, `QuestionT`, and
`ColourComplexityIsT` rows cover teams at least three; Flocchini's result additionally
excludes four, Mamino's square result has exactly four, and Dieudonné's result has at least
five. These restrictions are in the team class, not chosen by an algorithm. No row is booked.

The `Ω(1)` time row now states a worst-case admitted team-at-least-three instance requiring
at least one epoch (or having unbounded time), for any solver on that team class. The `Θ(1)`
row combines that lower bound with its uniform constant-time upper bound. There is no growth
clause for a constant function. This is a substantive strengthening of the previous additive
`NeedsOmegaTime` expression, whose constant lower bound was vacuous as a time bound. The
co-located-start precondition of row 3 is still not expressible in the generated model, and
the trade-off and exactly-three-cycles defects noted below remain.

**Headline.** No row is booked as PROVED.  Every row is now *stated over a model* (STATED ONLY),
with a diagnosis.  What is proved:

* **the survey's impossibility, with the paper's adversary**, over the engine of the model
  (`Proofs.colocated_unsolvable`, `Proofs.async_colocated_unsolvable`,
  `Proofs.async_colocated_not_solved`): for every program of every team `k ≥ 2` of the ASYNC
  variant (in fact of every transparent, fault-free ASYNC model of the family), the start with
  all the robots on one point has an **admitted** run — the FSYNC run with the same frame for
  every robot, the trace of a fair asynchronous execution — in which no regular `k`-gon is ever
  formed.  It cannot discharge the generated row, because the co-located start is not an
  instance of the model (`Proofs.colocated_not_wellFormed`) and the generated row has dropped
  the precondition (row 3);
* **a degenerate witness of team 2** (pitfall (d)), **withdrawn 5 Nov 2026**: two distinct points
  are a regular 2-gon (`Proofs.isRegularPolygon_two`), so the idle program of two robots solves
  every admitted instance of its team in time `0` (`Proofs.idle_two_solves`,
  `Proofs.idle_two_time`).  It made 14 rows true in the model and 3 rows false by the shape.  The
  sources call this case trivial ([Dieudonne2008Circle] §2: "We ignore the trivial cases
  `n ≤ 2`"), and the generator now gives the family the team `n ≥ 3`, so the witness has no team-two instance in the generated models; the row-by-row diagnostics were removed from `Proofs.lean`
  (the generic lemmas remain).

---

**24 Nov 2026 (deviation in the ASYNC proof of row 1, hub #732/#984).** The finish set of
[Flocchini2017Uniform] (p. 30) applies the locked/unlocking override whenever `E(S) ∪ R` is locked and
`R` unlocking. Lemma 5.3.11 (pp. 67-68) needs a fully satisfied target relocation to be kept, and the
printed rule fails it: six robots at clockwise angles 0°, 105°, 180°, 240°, 255°, 270° (the landing at
120° is redirected to 90°; the heaviest concordance class stays at 2). The Lean definition
(`AsyncCircleAlgorithm.finishSet`, guard `FinishOverride`, coordinator ruling of 23 Nov 2026) applies the
override only for `n ≤ 5`, or when `R` is not the target image of `I(S)`, or when some point of `R` is
unsatisfied. Row 1 is still STATED ONLY; when it is proved it is proved for the amended algorithm, and
the booking must say so. The guard in the locked case of Lemma 5.3.12 is an open stub (`mllb_override`,
`mllu_override`).

## 1. The goal layer (unchanged)

`MobilityMatters/Survey/UniformCircleFormation/Goal.lean` fixes the goal, its readings, the
measures and the defaults, and proves them non-vacuous and non-trivial.

| Lean declaration | the reading |
|---|---|
| `Goal` (= `Specs.FormsRegularPolygon`) | the robots reach the **vertices** of a regular `n`-gon, one robot on each vertex, and keep them |
| `GoalAsync`, `GoalSsync`, `GoalOpaqueLights`, `GoalOpaqueLightsFsync`, `GoalFatSsync`, `GoalFatAsyncLimited` | the goal of each variant; each is `Goal` (`goal…_iff`) |
| `IsRegularPolygon`, `FinishedAt` | the configuration is a regular `n`-gon; the task is finished in a round (`goal_iff_finishedAt`) |
| `FormationTime`, `EpochTime`, `Colours` | the survey's measures (`time`, `colours`) |
| `ngonVertex_injective`, `isRegularPolygon_injective` | the vertices are distinct, so the goal asks for `n` different points |
| `goal_satisfiable`, `goal_not_trivial`, `goal_not_allAt` | non-vacuity, non-triviality, and robots on one point never form the polygon |

---

## 2. The model (5 Nov 2026)

| piece | where | what it does |
|---|---|---|
| `PlaneFamily.uniformCircle` | `Assemble/Plane.lean` | the family's value of the assembler |
| `uniformCircleGoal` | `Assemble/Plane.lean` | `reading := .goal` (not read), `measure := .rounds`, `team := .any` |
| `PlaneWorld.WellFormed`, branch `.uniformCircle` | `Assemble/Plane.lean` | the start is injective (distinct points); the pattern is not read |
| `PlaneGoal.holds`, `holdsRun`, branch `.uniformCircle` | `Assemble/Plane.lean` | `Survey.UniformCircleFormation.Goal` of the positions (all robots, also in a faulty variant; every variant of the family is fault-free) |
| `PlaneGoal.holdsRunFrom`, branch `.uniformCircle` | `Assemble/Plane.lean` | `Survey.UniformCircleFormation.FinishedAt pos T`; it implies the goal (`holdsRun_of_holdsRunFrom`) and is monotone in `T` (`holdsRunFrom_mono`) |
| `assemble_instances_exist`, `assemble_starts_vary` | `Assemble/Plane.lean` | extended to the family (the spread configurations are injective) |
| `model_async`, `model_ssync`, `model_opaque_lights`, `model_opaque_lights_fsync`, `model_fat_ssync`, `model_fat_async_limited` | `Survey/UniformCircleFormation/Models.lean` (generated) | the six models; `model_<variant>_assumptions` checks the survey's assumptions |

**Faithfulness of the model (requirements).**

* **R1 (goal)**: the goal is the survey's statement: the vertices of a regular `n`-gon, one robot
  per vertex, kept for ever ("frozen at the vertices of a regular `n`-gon at every time
  `t ≥ t*`", [Flocchini2017Uniform] §2). Met.
* **R2 (distinct starts)**: met, by `WellFormed`.
* **R3 (the program, the frames, the scheduler, non-rigid moves, opacity in the Look, lights)**:
  as for the other plane families.  **Caveat:** an ASYNC run of the assembler is a round run
  that is the trace of a fair asynchronous execution, so an ASYNC upper bound proved in the model
  is an SSYNC-style result; the ASYNC epoch is the epoch of the round schedule.
* **R4 (the team)**: **met (5 Nov 2026)**.  Every source treats `n ≥ 3` ([Dieudonne2008Circle] §2;
  [Flocchini2017Uniform] §5 "a finite set of `n > 2` points"), and the generator now gives the
  family `team := .threePlus` (`PLANE_TEAM_EXCLUSIONS` of `scripts/generate_models.py`), so the
  trivial 2-gon is not in the model and the degenerate witness is gone
  (`Proofs.generated_team_three_plus`, `Proofs.generated_no_team_two`).
* **R5 (preconditions the axes do not carry)**: [Flocchini2017Uniform] `n ≠ 4`,
  [Mamino2016Square] `n = 4`, [Dieudonne2008Circle] `n ≥ 5`, [Mondal2017Uniform] "`n` and the side
  length are known", [Mondal2020Uniform] "given centre and radius": the first three are now
  encoded in their team classes; the last two are not in the model and make
  the sources' goal *stronger* than the model's (a polygon of a given size or place), so the
  model's rows are weaker than the papers' theorems.
* **R6 (the visibility radius)**: `fat-async-limited` gets the generator's `limited 1`, a
  placeholder radius.

---

## 3. The obligations, one row each

| # | variant | obligation (`Claims.uniform_circle_formation.…`) | kind | statement in words | goal | status |
|---|---|---|---|---|---|---|
| 1 | `async` | `obligation_Flocchini2017Uniform_async_0` | result | one uniform algorithm with `0` colours meets the goal in finite time on teams `n ≥ 3`, `n ≠ 4` ([Flocchini2017Uniform]) | `GoalAsync` | PROVED (`RowsAsync.obligation_Flocchini2017Uniform_async_0`) — hub task 720, accepted 24 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: n > 5 is Algorithm UCF with the extra guard FinishOverride; the time is only `finite`. Earlier: STATED ONLY (model generated; the former DEGENERATE (TEAM 2) witness is withdrawn: since 5 Nov 2026 the generated models have the team `n ≥ 3` (`PLANE_TEAM_EXCLUSIONS`; `Proofs.generated_team_three_plus`); needs the UCF algorithm in the engine) |
| 2 | `async` | `obligation_Mamino2016Square_async_1` | result | one uniform algorithm with `0` colours for the team class `n = 4` ([Mamino2016Square]) | `GoalAsync` | PROVED (`RowsAsync.obligation_Mamino2016Square_async_1`) — hub task 720, accepted 24 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: four robots use our own repaired program, not the printed cautious moves of [Mamino2016Square], which are NOT STATED. Earlier: STATED ONLY (model generated; the former DEGENERATE (TEAM 2) witness is withdrawn: since 5 Nov 2026 the generated models have the team `n ≥ 3` (`PLANE_TEAM_EXCLUSIONS`; `Proofs.generated_team_three_plus`); the team class now carries `n = 4`) |
| 3 | `async` | `obligation_lb_Flocchini2017Uniform_async_0` | lower bound | `QuestionT`: no uniform algorithm meets the goal in every instance it admits (the precondition "two robots start at the same point" is dropped) | `GoalAsync` | PROVED (`ColocatedRow.obligation_lb_Flocchini2017Uniform_async_0_proved`) (restricted: co-located starts only (instances := colocatedStart; re-proof of the paper's adversary)) — hub task 115, accepted 18 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (model generated; **statement defect** — the precondition is dropped, and the co-located starts are no instances of the model; formerly false by the shape (team-2 witness; withdrawn 5 Nov 2026 with the team `n ≥ 3`): open. The survey's impossibility itself is proved over the engine of the model, with the paper's adversary: `Proofs.async_colocated_unsolvable`, `Proofs.async_colocated_not_solved` — READY for a `QuestionOn` row over a model whose instances are the co-located starts) |
| 4 | `async` | `obligation_optimal_colours_async` | optimality | `ColourComplexityIsT M 0 (Bound.atLeast (fun _ => 3))`: a solver with `0` colours exists (every algorithm of an oblivious model has `0` colours) | `GoalAsync` | PROVED (`RowsAsync.obligation_optimal_colours_async`) — hub task 720, accepted 24 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: n = 4 uses our own repaired program and n > 5 the extra guard FinishOverride; the lower half is trivial, 0 colours. Earlier: STATED ONLY (20 Nov 2026: a PROVED booking by convergence hub task 136 was withdrawn; accept.py had matched the same row name in this family's tracker; model generated; the former DEGENERATE (TEAM 2) witness is withdrawn: since 5 Nov 2026 the generated models have the team `n ≥ 3` (`PLANE_TEAM_EXCLUSIONS`; `Proofs.generated_team_three_plus`); the lower half is trivial in an oblivious model) |
| 5 | `async` | `open_async_uniform_circle_formation_0` | open question | can oblivious robots without lights form a uniform circle in `O(1)` epochs, rigid or non-rigid? ([Feletti2024Optimal]) | — | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True`; earlier: STATED ONLY (placeholder `True`; model generated) |
| 6 | `ssync` | `obligation_Dieudonne2008Circle_ssync_0` | result | `ClaimTOn`: one uniform algorithm with `0` colours and finite time on teams `n ≥ 3`, `n ∉ {4, 6, 8}` ([Dieudonne2008Circle] Thm 16 p.10, SSYNC) | `GoalSsync` | PROVED (`RowsSsync.obligation_Dieudonne2008Circle_ssync_0_discharged`) — hub task 936, accepted 24 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: by the ASYNC program of [Flocchini2017Uniform] Theorem 6.1, not Dieudonné's own algorithm; the time is only `finite`. Earlier: STATED ONLY — 25 Nov 2026 (hub task 323): model FAITHFUL to [Dieudonne2008Circle] §2 (the SSM model of [SY96], non-rigid; arXiv cs/0607060v1 checked). The result row is restated (CHANGED_BY_DESIGN) on the source's team class `n ≥ 3`, `n ∉ {4, 6, 8}` (Thm 16 p.10; §5 p.14 leaves 4, 6, 8 open; the survey's `n ≥ 5` admitted 6 and 8 and dropped 3), credited only through `obligation_Dieudonne2008Circle_ssync_0_at_model`. Colours (row 7): tight, sources [Flocchini2017Uniform] (ASYNC ⇒ SSYNC) and, for `n = 4`, [Mamino2016Square] (Flocchini2017 p.2 defers four robots to it); one program dispatching on `n` covers every `n ≥ 3`; STATED ONLY. Time: no source; nothing to state. Earlier: STATED ONLY (model generated; the former DEGENERATE (TEAM 2) witness is withdrawn: since 5 Nov 2026 the generated models have the team `n ≥ 3` (`PLANE_TEAM_EXCLUSIONS`; `Proofs.generated_team_three_plus`)) |
| 7 | `ssync` | `obligation_optimal_colours_ssync` | optimality | `ColourComplexityIsT M 0 (Bound.atLeast (fun _ => 3))` | `GoalSsync` | PROVED (`RowsSsync.obligation_optimal_colours_ssync_discharged`) — hub task 936, accepted 24 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: n = 4 uses our own repaired program; the lower half is trivial, 0 colours. Earlier: STATED ONLY (model generated; the former DEGENERATE (TEAM 2) witness is withdrawn: since 5 Nov 2026 the generated models have the team `n ≥ 3` (`PLANE_TEAM_EXCLUSIONS`; `Proofs.generated_team_three_plus`)) |
| 8 | `opaque-lights` | `obligation_Feletti2023Schedulers_opaque_lights_0` | result | some algorithm with `O(1)` colours and time `O(n)` epochs ([Feletti2023Schedulers]) | `GoalOpaqueLights` | PROVED (`OpaqueLightsLinear.obligation_Feletti2023Schedulers_opaque_lights_0_discharged`) — hub task 6288, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: follows from the O(1)-epoch solver of #6287 (existential, exact real positions); the algorithm of the source is not formalised; collision-freedom is not in the goal (D2); team ≥ 3 (D3). Earlier: STATED ONLY (model generated, time measured in epochs of the round schedule; the former DEGENERATE (TEAM 2) witness is withdrawn: since 5 Nov 2026 the generated models have the team `n ≥ 3` (`PLANE_TEAM_EXCLUSIONS`; `Proofs.generated_team_three_plus`)) Audit #322 (25 Nov 2026): the source's bound, stated since 22 Dec 2026 over frames that are fixed for the whole run (`framePersistence := .perRun`), as in the papers; before that date the adversary could re-choose them at every activation (D1). D2: no collision-freedom in the goal. D3: team ≥ 3. |
| 9 | `opaque-lights` | `obligation_Feletti2023Log_opaque_lights_1` | result | `O(1)` colours, `O(log n)` epochs ([Feletti2023Log]) | `GoalOpaqueLights` | PROVED (`OpaqueLightsConstant.obligation_Feletti2023Log_opaque_lights_1_discharged`) — hub task 6287, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (model generated; the former DEGENERATE (TEAM 2) witness is withdrawn: since 5 Nov 2026 the generated models have the team `n ≥ 3` (`PLANE_TEAM_EXCLUSIONS`; `Proofs.generated_team_three_plus`)) Audit #322 (25 Nov 2026): the source's bound, stated since 22 Dec 2026 over frames that are fixed for the whole run (`framePersistence := .perRun`), as in the papers; before that date the adversary could re-choose them at every activation (D1). D2: no collision-freedom in the goal. D3: team ≥ 3.; proof submitted 23 Dec 2026 (hub task 6287: `OpaqueLightsConstant.obligation_Feletti2023Log_opaque_lights_1_discharged`, MobilityMatters/Survey/UniformCircleFormation/Rows/OpaqueLightsConstant.lean; independent automated review ok; coordinator acceptance pending) |
| 10 | `opaque-lights` | `obligation_Pattanayak2024TimeColor_opaque_lights_2` | result | for every fixed `x ≥ 1`, `O(n^(1/2^x))` colours and `O(x)` epochs ∧ the Corollary 2 endpoint (`O(1)` colours, `O(log log n)` epochs) ([Pattanayak2024TimeColor] Thm 1 and Cor. 2, p. 11) | `GoalOpaqueLights` | PROVED (`OpaqueLightsConstant.obligation_Pattanayak2024TimeColor_opaque_lights_2_discharged`) — hub task 6287, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY. Hub task 322: the statement defect is fixed (both measures and the endpoint stated). D5: one fixed palette per program, so the row follows only from row 11 ([Feletti2024Optimal] Thm 1; `Reductions.opaque_constant_implies_tradeoff_row`) and is not a trade-off witness. D1: since 22 Dec 2026 the frames are fixed for the whole run, as in the papers.; proof submitted 23 Dec 2026 (hub task 6287: `OpaqueLightsConstant.obligation_Pattanayak2024TimeColor_opaque_lights_2_discharged`, MobilityMatters/Survey/UniformCircleFormation/Rows/OpaqueLightsConstant.lean; independent automated review ok; coordinator acceptance pending) |
| 11 | `opaque-lights` | `obligation_Feletti2024Optimal_opaque_lights_3` | result | `O(1)` colours, `O(1)` epochs ([Feletti2024Optimal]) | `GoalOpaqueLights` | PROVED (`OpaqueLightsConstant.obligation_Feletti2024Optimal_opaque_lights_3_discharged`) — hub task 6287, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (model generated; the former DEGENERATE (TEAM 2) witness is withdrawn: since 5 Nov 2026 the generated models have the team `n ≥ 3` (`PLANE_TEAM_EXCLUSIONS`; `Proofs.generated_team_three_plus`)) Audit #322 (25 Nov 2026): the source's bound, stated since 22 Dec 2026 over frames that are fixed for the whole run (`framePersistence := .perRun`), as in the papers; before that date the adversary could re-choose them at every activation (D1). D2: no collision-freedom in the goal. D3: team ≥ 3.; proof submitted 23 Dec 2026 (hub task 6287: `OpaqueLightsConstant.obligation_Feletti2024Optimal_opaque_lights_3_discharged`, MobilityMatters/Survey/UniformCircleFormation/Rows/OpaqueLightsConstant.lean; independent automated review ok; coordinator acceptance pending) |
| 12 | `opaque-lights` | `obligation_lb_Feletti2024Optimal_opaque_lights_0` | lower bound | a solver has an admitted team `n ≥ 3` instance taking at least one epoch or unbounded time | `GoalOpaqueLights` | PROVED (`OpaqueLightsRemaining.obligation_lb_Feletti2024Optimal_opaque_lights_0_discharged`) — hub task 937, accepted 7 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (model generated; worst-case constant lower bound on the uniform solver; open) |
| 13 | `opaque-lights` | `obligation_optimal_time_opaque_lights` | optimality | uniform `ClaimT` upper bound and the worst-case constant lower bound of row 12 | `GoalOpaqueLights` | PROVED (`OpaqueLightsConstant.obligation_optimal_time_opaque_lights_discharged`) — hub task 6287, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (model generated; both halves are stated for the team class; open) Audit #322 (25 Nov 2026): the source's bound, stated since 22 Dec 2026 over frames that are fixed for the whole run (`framePersistence := .perRun`), as in the papers; before that date the adversary could re-choose them at every activation (D1). D2: no collision-freedom in the goal. D3: team ≥ 3.; proof submitted 23 Dec 2026 (hub task 6287: `OpaqueLightsConstant.obligation_optimal_time_opaque_lights_discharged`, MobilityMatters/Survey/UniformCircleFormation/Rows/OpaqueLightsConstant.lean; independent automated review ok; coordinator acceptance pending) |
| 14 | `opaque-lights` | `open_opaque_lights_uniform_circle_formation_0` | open question | the exact minimum number of colours for `O(1)`-epoch UCF in ASYNC ([Feletti2024Optimal]) | — | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True`; earlier: STATED ONLY (placeholder `True`; model generated) |
| 15 | `opaque-lights` | `open_opaque_lights_uniform_circle_formation_1` | open question | UCF with non-rigid moves in the luminous opaque model ([Feletti2024Optimal]) | — | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True`; earlier: STATED ONLY (placeholder `True`; model generated) |
| 16 | `opaque-lights-fsync` | `obligation_Feletti2018Opaque_opaque_lights_fsync_0` | result | `O(1)` colours, `O(1)` rounds ([Feletti2018Opaque]) | `GoalOpaqueLightsFsync` | PROVED (`OpaqueLightsFsyncRemaining.obligation_Feletti2018Opaque_opaque_lights_fsync_0_discharged`) — hub task 938, accepted 1 Dec 2026 (Standing user instruction 18 Nov 2026: verify and proceed, accept and commit). Earlier: STATED ONLY (model generated; the former DEGENERATE (TEAM 2) witness is withdrawn: since 5 Nov 2026 the generated models have the team `n ≥ 3` (`PLANE_TEAM_EXCLUSIONS`; `Proofs.generated_team_three_plus`)) Audit #322 (25 Nov 2026): the source's bound, stated **in a stronger model** (frames re-chosen every activation, D1; the papers fix one frame per robot), so the row states more than the source and may be unprovable for the papers' algorithms. D2: no collision-freedom in the goal. D3: team ≥ 3. |
| 17 | `opaque-lights-fsync` | `obligation_Feletti2023Schedulers_opaque_lights_fsync_1` | result | `O(1)` colours and time `O(1)` on teams `n ≥ 3` (`ClaimT`); the paper's "three cycles" are those of its own part, after Complete Visibility and two preliminary rounds | `GoalOpaqueLightsFsync` | PROVED (`RowsOpaqueLightsFsync.obligation_Feletti2023Schedulers_opaque_lights_fsync_1_discharged`) — exact bound statement; caveat: through the #1884 solver, not the paper's algorithm — hub task 6102, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked after the binding recheck). Earlier: STATED ONLY — 15 Nov 2026 (hub task 76, defect queue item 41): restated from `Bound.atMost 3` (11 Nov; `Bound.exact 3` before) to `O(1)`; no theorem. The row is now the upper half of row 18 (`Reductions.opaque_fsync_three_implies_optimal`, the identity). Audit #322 (25 Nov 2026): the source's bound, stated **in a stronger model** (frames re-chosen every activation, D1; the papers fix one frame per robot), so the row states more than the source and may be unprovable for the papers' algorithms. D2: no collision-freedom in the goal. D3: team ≥ 3. |
| 18 | `opaque-lights-fsync` | `obligation_optimal_time_opaque_lights_fsync` | optimality | the row-17 claim (`O(1)` colours and time, teams n >= 3) AND a solver has an admitted team >= 3 instance taking at least one round | `GoalOpaqueLightsFsync` | PROVED (`RowsOpaqueLightsFsync.obligation_optimal_time_opaque_lights_fsync_discharged`) — exact bound statement; caveat: through the #1884 solver, not the paper's algorithm — hub task 6102, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked after the binding recheck). Earlier: STATED ONLY (model generated; no theorem). Since 15 Nov 2026 (hub task 76) row 17 is exactly its first conjunct (`Reductions.opaque_fsync_three_implies_optimal`); the former statement defect of row 17 is fixed. Audit #322 (25 Nov 2026): the source's bound, stated **in a stronger model** (frames re-chosen every activation, D1; the papers fix one frame per robot), so the row states more than the source and may be unprovable for the papers' algorithms. D2: no collision-freedom in the goal. D3: team ≥ 3. |
| 19 | `fat-ssync` | `obligation_Mondal2017Uniform_fat_ssync_0` | result | `0` colours, finite time ([Mondal2017Uniform], a regular `n`-gon of **given side**, `n` and the side known, one axis) | `GoalFatSsync` | NOT STATED (hub task 321, `RESULT_NOT_STATED`; ruling of 23 Nov 2026; engine finding PL-fat). **23 Nov 2026:** the plane engine imposes the fat bodies (`FatConfig`) on the start only and the goal does not ask for collision-freedom, while [Mondal2017Uniform]'s discs are physical obstructions (sec. 1.1 p.2) and Thm 1 (p.11) forms the circle "without collision"; the common unit (the radius, p.3) and the side length `a > 3` are not in the model. Earlier: STATED ONLY. |
| 20 | `fat-ssync` | `obligation_optimal_colours_fat_ssync` | optimality | `ColourComplexityIsT M 0 (Bound.atLeast (fun _ => 3))` | `GoalFatSsync` | NOT STATED (hub task 321, `RESULT_NOT_STATED`; ruling of 23 Nov 2026; engine finding PL-fat). **23 Nov 2026:** the plane engine imposes the fat bodies (`FatConfig`) on the start only and the goal does not ask for collision-freedom, while [Mondal2017Uniform]'s discs are physical obstructions (sec. 1.1 p.2) and Thm 1 (p.11) forms the circle "without collision"; the common unit (the radius, p.3) and the side length `a > 3` are not in the model. Earlier: STATED ONLY. |
| 21 | `fat-async-limited` | `obligation_Mondal2020Uniform_fat_async_limited_0` | result | `0` colours, finite time ([Mondal2020Uniform], given centre and radius, compass, limited visibility) | `GoalFatAsyncLimited` | NOT STATED (hub task 321, `RESULT_NOT_STATED`; ruling of 23 Nov 2026; engine finding PL-fat). **23 Nov 2026:** the generated model is blind (`visibility = limited 1`, fat centres at distance at least 2, D1): argued (not machine-checked) to make the row false (a collinear start with a common scale and simultaneous activation translates rigidly); the common origin, axes and unit and the given centre and radius ([Mondal2020Uniform] sec. 4.1 p.16) are not expressible, and collision-freedom is missing. PLANE_SKIP declined. Earlier: STATED ONLY. |
| 22 | `fat-async-limited` | `obligation_optimal_colours_fat_async_limited` | optimality | `ColourComplexityIsT M 0 (Bound.atLeast (fun _ => 3))` | `GoalFatAsyncLimited` | NOT STATED (hub task 321, `RESULT_NOT_STATED`; ruling of 23 Nov 2026; engine finding PL-fat). **23 Nov 2026:** the generated model is blind (`visibility = limited 1`, fat centres at distance at least 2, D1): argued (not machine-checked) to make the row false (a collinear start with a common scale and simultaneous activation translates rigidly); the common origin, axes and unit and the given centre and radius ([Mondal2020Uniform] sec. 4.1 p.16) are not expressible, and collision-freedom is missing. PLANE_SKIP declined. Earlier: STATED ONLY. |
| 23 | `opaque-lights` | `obligation_optimal_colours_opaque_lights` | optimality | the survey's `Θ(1)` colours: one uniform algorithm with `O(1)` colours and `O(1)` epochs on teams `n ≥ 3` (the statement of the [Feletti2024Optimal] result row); the trivial lower half (at least one colour) is not stated, the exact minimum is open | `GoalOpaqueLights` | PROVED (`OpaqueLightsConstant.obligation_optimal_colours_opaque_lights_discharged`) — hub task 6287, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — 14 Nov 2026, hub task 36: new definition; no proof asked, none written Audit #322 (25 Nov 2026): the source's bound, stated since 22 Dec 2026 over frames that are fixed for the whole run (`framePersistence := .perRun`), as in the papers; before that date the adversary could re-choose them at every activation (D1). D2: no collision-freedom in the goal. D3: team ≥ 3.; proof submitted 23 Dec 2026 (hub task 6287: `OpaqueLightsConstant.obligation_optimal_colours_opaque_lights_discharged`, MobilityMatters/Survey/UniformCircleFormation/Rows/OpaqueLightsConstant.lean; independent automated review ok; coordinator acceptance pending) |
| 24 | `opaque-lights-fsync` | `obligation_optimal_colours_opaque_lights_fsync` | optimality | the survey's `Θ(1)` colours: one uniform algorithm with `O(1)` colours and `O(1)` rounds on teams `n ≥ 3` (the statement of the [Feletti2018Opaque] result row; the at-most-three-rounds row of [Feletti2023Schedulers] is not used: its "three cycles" count only its own part, p. 23) | `GoalOpaqueLightsFsync` | PROVED (`RowsOpaqueLightsFsync.obligation_optimal_colours_opaque_lights_fsync_discharged`) — exact bound statement; caveat: through the #1884 solver, not the paper's algorithm — hub task 6102, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked after the binding recheck). Earlier: STATED ONLY — 14 Nov 2026, hub task 36: new definition; no proof asked, none written; unaffected by the restatement of row 17 on 15 Nov 2026 (hub task 76) Audit #322 (25 Nov 2026): the source's bound, stated **in a stronger model** (frames re-chosen every activation, D1; the papers fix one frame per robot), so the row states more than the source and may be unprovable for the papers' algorithms. D2: no collision-freedom in the goal. D3: team ≥ 3. |

**Not stated (no definition in `Claims.lean`, so no row):** the survey's lower bound
`Ω(1)` on the colours of `opaque-lights` ([Feletti2024Optimal], "trivial: at least one colour";
audit of 24 Oct, `verify/ranking-notes.md`).  The colour optimality of `opaque-lights` and
`opaque-lights-fsync` (`Θ(1)`, no exact value recorded) is stated since 14 Nov 2026 (rows 23 and 24).

---

## 4. The open rows, ranked by value per effort

| rank | rows | what it takes | value | effort |
|---|---|---|---|---|
| 1 | 3 | **done in the engine** (`Proofs.async_colocated_unsolvable`); to book the row, `scripts/formalize.py` must state it as `QuestionOn` over a model whose instances are the co-located starts (an assembler flag selecting those starts, and the generator emitting that model) | high: it is the survey's only impossibility in the family | small (assembler flag + generator); not done here because `formalize.py` is off limits |
| 2 | 1, 2, 4, 6–11, 16, 19–22 | ~~decide R4~~ **DONE 5 Nov 2026**: `team := .threePlus` (`PLANE_TEAM_EXCLUSIONS`); the degenerate witness is gone and these rows are honest, and open | — | — |
| 3 | 10, 12, 13, 17, 18 | fix the statements in `scripts/formalize.py`: the Pattanayak trade-off with its parameter `x`; "three cycles" as `Bound.atMost 3` | medium | small |
| 4 | 16, 17 (and 6) | a genuine small-team solver, e.g. **three** robots forming an equilateral triangle under FSYNC with lights (TEAM 3), or under SSYNC without lights | medium–high (the first non-degenerate solver of the family) | high: equivariant geometry of the snapshot for every frame, and collinear starts |
| 5 | 1, 2, 6, 8, 9, 11, 19, 21 | the papers' algorithms in the engine (SEC, analogy classes, non-rigid ASYNC) | very high | very high |
| — | 5, 14, 15 | open questions of the survey (placeholder `True`) | — | — |

---

## 5. The assumptions of each variant, and where they are realised

The axes of each model are in `Survey/UniformCircleFormation/Models.lean`
(`axes_<variant>`): `body` (`PlaneBody.holds`: `Plane.PointConfig` / `Plane.FatConfig` on the
start), `scheduler` (`PlaneScheduler.holdsRun`: `Schedule.IsSSync`, `Schedule.IsFSync`, the
fair ASYNC trace `PlaneAsync.holdsRun`), `memory` (`Common.LightConstraint`), `frames`
(`Common.FramesAllowed` with `PlaneFrames.group`), `movement` (`Plane.RigidMove` /
non-rigid with `δ = 1`), `visibility` and `opacity` (the *Look*: `planeLightSystem` /
`planeSightSystem`), `faults` (`NoFaults`).  The axes a variant does not record take the
level-0 value of the plane (`PLANE_DEFAULTS`), and `fat-async-limited` records `body = fat`,
the level-0 value (`PlaneAxes.recorded`).

---

## 6. Notes for the main session

* **Count.** 22 generated identifiers: rows 1–4, 6–13 and 16–22 are `obligation_…` (19 ids:
  11 results, the `lb_…` rows 3 and 12, and the `optimal_…` rows 4, 7, 13, 18, 20, 22), and
  rows 5, 14, 15 are `open_…` (3 ids).  The earlier count of 20 in this file (and in
  `verify/survey/STATUS.md`) left out the open placeholders and counted the unstated `Ω(1)`
  colours row.
* **Imports to add** to `MobilityMatters.lean` (not this worker's file):
  `MobilityMatters.Survey.UniformCircleFormation.Models` and
  `MobilityMatters.Survey.UniformCircleFormation.Proofs` and `MobilityMatters.Survey.UniformCircleFormation.TeamShapes`; all are already imported.
* **Axioms.** Every declaration of `Proofs.lean` and the new assembler theorems depend on
  `propext`, `Classical.choice` and `Quot.sound` at most (`#print axioms`, checked).

## 6 November 2026 — implementation examination

No generated result or lower-bound row was discharged in this examination; the
statuses in §3 remain unchanged. `Survey/UniformCircleFormation/Reductions.lean`
proves conditional dependencies on the generated models: row 11 implies rows
8, 9 and 10 (`opaque_constant_implies_linear`,
`opaque_constant_implies_logarithmic`, `opaque_constant_implies_tradeoff_row`),
and row 17 is the first conjunct of row 18 (`opaque_fsync_three_implies_optimal`). These are
implications, not algorithms or proofs of those rows. In particular row 10
still omits the survey's parameterized trade-off. The time implications use
the framework's additive big-O convention.

Rows examined and not done:

* **1, 2, 4, 6, 7:** no uniform solver for the required teams is formalized;
  the existing two-robot solver has no instance in the generated team class.
* **3:** the generated model requires distinct starts, while the paper's
  impossibility requires a coincident start. The generator and assembler need
  a co-located-start model and a `QuestionOnT` precondition; the existing
  engine-level adversary does not prove the generated row.
* **8–11:** an opaque luminous uniform solver is missing. Row 11 would also
  give rows 8–10, but row 10's bounds need a generator fix to express the
  survey's trade-off.
* **12, 13:** no same-model solver is available to establish the required
  non-vacuity of the lower bound; row 13 also needs the row 11 upper bound.
* **16–18:** no all-team FSYNC solver is formalized. Rows 17 and 18 are the
  same generated proposition; their exact-three time bound needs correction
  to an upper bound in the generator to match the survey.
* **19–22:** no all-team fat-robot solver is formalized, and the cited
  algorithms' given side length or given centre and radius are absent from
  the model. The limited visibility radius is a fixed placeholder.
* **5, 14, 15:** these open-question placeholders are `True`, not formalized
  questions; proving `True` would not answer them.

The reductions module was built in isolation, and `#print axioms` on all five
new theorems reported only `propext`, `Classical.choice`, and `Quot.sound`.

## Statement defects fixed — 11 Nov 2026 (fix queue, defect queue item 4)

The generator's reviewed table of uniform circle formation (`uniform_circle_team_shape`,
`scripts/formalize.py`) now reads three rows faithfully; the generated `Claims.lean` changes in
these three statements only.  No program of the models meets them yet, so they stay STATED ONLY
(a status that stays the same with a faithful statement instead of a defective one).

| obligation | status | Lean theorem | note |
|---|---|---|---|
| `obligation_Feletti2023Schedulers_opaque_lights_fsync_1` | PROVED (`RowsOpaqueLightsFsync.obligation_Feletti2023Schedulers_opaque_lights_fsync_1_discharged`) — exact bound statement; caveat: through the #1884 solver, not the paper's algorithm — hub task 6102, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked after the binding recheck). Earlier: STATED ONLY — 11 Nov 2026: statement defect fixed: time `Bound.atMost 3` (the source's "three cycles" is an upper bound; `Bound.exact 3` asked every instance to take exactly three) | — | — |
| `obligation_optimal_time_opaque_lights_fsync` | PROVED (`RowsOpaqueLightsFsync.obligation_optimal_time_opaque_lights_fsync_discharged`) — exact bound statement; caveat: through the #1884 solver, not the paper's algorithm — hub task 6102, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked after the binding recheck). Earlier: STATED ONLY — 11 Nov 2026: statement defect fixed: the constant optimality (the survey's "Constant"), the claim `O(1)` time and a solver's admitted team ≥ 3 instance taking at least one epoch, as for `opaque-lights` | — | — |
| `obligation_Pattanayak2024TimeColor_opaque_lights_2` | PROVED (`OpaqueLightsConstant.obligation_Pattanayak2024TimeColor_opaque_lights_2_discharged`) — hub task 6287, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — 11 Nov 2026: statement defect fixed: the trade-off restored, for every fixed `x ≥ 1`, `O(n^(1/2^x))` colours and `O(x)` epochs. 25 Nov 2026 (hub task 322): stale 'not read off' comment removed; endpoint conjunct added (Corollary 2, `O(log log n)` epochs, `O(1)` colours); proof submitted 23 Dec 2026 (hub task 6287: `OpaqueLightsConstant.obligation_Pattanayak2024TimeColor_opaque_lights_2_discharged`, MobilityMatters/Survey/UniformCircleFormation/Rows/OpaqueLightsConstant.lean; independent automated review ok; coordinator acceptance pending) | — | — |
| `obligation_lb_Flocchini2017Uniform_async_0` | PROVED (`ColocatedRow.obligation_lb_Flocchini2017Uniform_async_0_proved`) (restricted: co-located starts only (instances := colocatedStart; re-proof of the paper's adversary)) — hub task 115, accepted 18 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — 11 Nov 2026: statement defect kept: its precondition (two robots on one point) needs a model admitting co-located starts, an assembler change (the impossibility itself is proved over the engine, `Proofs.async_colocated_unsolvable`) | — | — |

## Audit against the sources — 23 Nov 2026 (hub task 321)

async: R1 [Flocchini2017Uniform] Thm 6.1, R2 [Mamino2016Square] Thm 8, R3 co-located impossibility (hub task 115),
R4 colours 0 tight, R5 time unknown, R6 open question ([Feletti2024Optimal] sec. 8 p.20) FAITHFUL; the goal measures
rounds, not epochs (doc line of the model). R4's uniform program needs Mamino's algorithm to be collision-free
(Flocchini's is: p.59, proof of Lemma 5.3.4): a proof obligation. fat-ssync: [Mondal2017Uniform] Thm 1 and the colour
optimality NOT STATED (rows 19, 20): no collision-freedom or physical obstruction, no common unit; point-robot algorithms
would prove the generated row. fat-async-limited: [Mondal2020Uniform] Thm 1 and the colour optimality NOT STATED (rows
21, 22): the generated model is blind (`visibility = limited 1 < 2`) and the row is false over it by an argued refutation;
the common origin and unit and the given circle are not expressible. PLANE_SKIP declined. The model docstrings carry the
audit (`PLANE_UNRECORDED_FIXED` doc entries); `TeamShapes.lean` no longer restates the two withdrawn rows.

## Audit against the sources — 25 Nov 2026 (hub task 322)

Audit #322 (23-24 Nov 2026; ruling of 23 Nov 2026; independent review of 25 Nov 2026, ACCEPT WITH FOLLOW-UPS).
**opaque-lights:** [Feletti2023Schedulers] `O(n)` (p. 23), [Feletti2023Log] `O(log n)` (p. 1, p. 15),
[Feletti2024Optimal] Thm 1 (p. 20), the colour and time optimality are faithful **to the sources' bounds, stated over
a stronger adversary (D1: frames re-chosen at every activation; the papers fix one frame per robot), so they state more
than the theorems**; the `Ω(1)`-epoch lower bound and the two open questions ([Feletti2024Optimal] §8 p. 20, text only)
are faithful. [Pattanayak2024TimeColor] Thm 1 (p. 11) is stated for every fixed `x ≥ 1`, together with the endpoint
conjunct of Corollary 2 (p. 11: `O(log log n)` epochs, `O(1)` colours). Deviation D5: one fixed palette per program, so
the trade-off row follows only from [Feletti2024Optimal] Thm 1 (`Reductions.opaque_constant_implies_tradeoff_row`,
standard axioms). **opaque-lights-fsync:** [Feletti2018Opaque] (§5 p. 14), [Feletti2023Schedulers] (task 76) and the
colour and time optimality are faithful to the sources' bounds, in the same stronger model (D1). Declared deviations,
both variants: D1 frames re-chosen at every activation (since 22 Dec 2026 only in `opaque-lights-fsync`; `opaque-lights` fixes them per run; `Parts.framesOkRun`, `Assemble/Plane/Compose.lean:172`; engine
finding `PE-frames-per-activation`; follow-up engine task "plane: frames fixed per robot for the whole run (D1)");
D2 collision-freedom is not in the goal; D3 team ≥ 3; D4 (ASYNC) the light is set at Compute rather than Move. The
model docstrings carry D1-D5 (generated, `MODEL_NOTES`). Survey-data note for the user: Pattanayak2024TimeColor
"Abstract only" becomes "Theorem 1 and Corollaries 1-2, p. 11".
