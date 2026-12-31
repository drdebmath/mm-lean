# `scattering` — the model, and the status of the family's obligations

**25 December 2026 (coin models).** The rows of `weak-multiplicity`, `limited` and
`async-rigid-blind` are bound to hand-written models with coins
(`Survey/Scattering/WeakMultiplicityCoinModel.lean`, `LimitedCoinModel.lean`,
`AsyncRigidBlindCoinModel.lean`; hub tasks 7061, 7063, 7065). There the size is the number of robots
and the time is the expected time. Ten of these rows are proved (the last two, rows 18 and 20, by hub task 7085). Two lower bounds that had no
statement are generated and proved (rows 21 and 22; hub tasks 7062, 7064). The bound of row 14 is
corrected to `O(2^(2 n^2))`, and the time bounds of `weak-multiplicity` read the number of robots.
The text below on the missing coins describes the generated models.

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

No status change. The "false as generated" refutations of the ASYNC rows 11, 12, 14, 15
transfer: the home run is a fair round run, hence an event run (`Proofs.no_solver` has an event
case).

**Family:** `scattering` (mobile robots in the plane) — 6 variants, **22** generated
identifiers (`data/problems/symmetry-breaking/scattering.json`; the `obligation_…` and `open_…`
definitions of namespace `scattering` in `MobilityMatters/Formalization/Claims.lean`: 19
`obligation_…` rows and 3 `open_…` rows, see §6).  The previous version of this file listed 14
rows under old variant names and a status word (`PENDING model`) that the dashboard does not
read; it is replaced by the table of §3.

**5 November 2026 (the family gets a model).** The plane assembler
(`MobilityMatters/Assemble/Plane.lean`) has a fifth family, `PlaneFamily.scattering`, with the
goal `scatteringGoal r` (`PlaneGoal.scatterRadius r`): the robots reach pairwise distinct points
and stay there (`Survey.Scattering.Scatters`, i.e. `Specs.Scatters`), and for `r = some V` the
connectivity-preserving reading from a connected start (`Survey.Scattering.ScattersPreservingVisibility V`).
It is read from a round as `scatteringFrom` (`scatteringHolds_of_from`, `scatteringFrom_mono`).
The robots of an instance **may start on common points** (`WellFormed` puts no condition on the
start): the family is about removing multiplicities ("`n` robots start at points of the plane,
several possibly at the same point").  `scripts/generate_models.py` routes the family
(`FAMILIES`, `PLANE_SKIP`, `PLANE_SCATTER_RADII = {"limited": "some 1"}`, and the goal branch of
`emit_plane_family`), and `MobilityMatters/Survey/Scattering/Models.lean` (generated) has a model
for **all six** variants, each with `model_<variant>_assumptions` (by `decide`).  The proofs are
in `MobilityMatters/Survey/Scattering/Proofs.lean`.

**6 November 2026 (the generator switch, family 8: team-from-instance shapes).** The
generated models are now `Plane.assembleT axes goal` (`Models.model_<variant>`, with
`model_<variant>_teamAt`): the team belongs to the **instance**, and an algorithm is **one
program, uniform across teams** (`TEAM_SHAPES_ENABLED` and `scattering_team_shape` of
`scripts/formalize.py`; `generate_models.py` routes the family to `assembleT`).  The starts are
unchanged (any start, multiplicities allowed; for `limited` the connected-start precondition
stays in the goal, R3).  The obligations are `ClaimT`, `QuestionT`, `ColourComplexityIsT`,
`NeedsOmegaTimeT` and `ThetaBoundTimeT` on the **team class of their sources**, which is
**every team** (`Bound.finite`, i.e. every `n ≥ 2`, the variants' own team `any`) for every
row: [Dieudonne2009Scatter] (Lemma 1 and the randomized algorithm, "`n` robots"),
[Clement2010Cost], [Bramas2017RandomBit] (Corollary 4.1, Theorem 4.5), [Lechine2019Asynchronous]
(Algorithms 1 and 3; "`n > 1` robots") and [Izumi2018Connectivity] are all stated for every
number of robots, and the survey records no team precondition.  The family has no
per-instance `Needs` row and no scoped impossibility, so no row changes its kind.  The
fixed-team proofs are carried over by `assembleT_questionT_of_question` (`Proofs.questionT`,
`Proofs.no_solverT`, `Proofs.needsOmegaTimeT_vacuous`), and the non-vacuity witness by
`assembleT_met_exact_of_old` (`Proofs.goal_met_T`).  **Every booked row keeps its status**:
row 3 PROVED (DETERMINISTIC ONLY), rows 7, 18, 20 VACUOUS; counts unchanged (1 restricted,
3 vacuous, 16 stated).  `Survey/Scattering/TeamShapes.lean` is now a file of aliases of the
generated models (checked by `rfl`).

**Headline.** No row is booked as PROVED in the generated model.  **The engine has no coins**:
every variant of the family is randomized, but its robots are oblivious and the state of an
oblivious robot is `Unit` (`planeState .oblivious`), so every generated model is, in effect,
the *deterministic* model of its variant.  What is proved:

* **the survey's deterministic impossibility, with the paper's adversary**
  ([Dieudonne2009Scatter] §3.1, Lemma 1): for every per-team program of every team `k ≥ 2` of every
  fault-free, transparent scattering model whose scheduler is FSYNC, SSYNC or ASYNC, the start
  with all the robots on one point — an **instance** of the model — has an **admitted** run (the
  FSYNC run with the same frame for every robot: a fair SSYNC schedule, and the trace of a fair
  asynchronous execution) in which the robots never stand on distinct points
  (`Proofs.colocated_unsolvable`, `Proofs.no_solver`); so no uniform program of the
  `assembleT` model solves every instance either (`Proofs.questionT`, `Proofs.no_solverT`: the
  uniform program run on the co-located start's team is one per-team program).  Over the
  **deterministic twin** of `ssync-randomized` (`algorithm := .deterministic`, on `assembleT`)
  this is the survey's statement with its precondition, for every team
  (`Proofs.deterministic_impossible`, a `QuestionT` on `Bound.finite`), and the twin is not
  degenerate: its goal is met (`Proofs.deterministic_goal_met`, `QuestionOnT.Met` on
  `Bound.finite`);
* **non-vacuity** of every generated model: the idle program of two robots solves every admitted
  instance whose robots start apart (`Proofs.idle_solves_injective`); made uniform, it meets the
  goal on a covered instance of the class of all teams (`Proofs.goal_met_T`,
  `Proofs.models_goal_met`);
* **the consequences for the rows**, all flags: every upper-bound row (`ClaimT`,
  `ColourComplexityIsT`, `ThetaBoundTimeT`) is **false by the shape** (`Proofs.not_…_shape`) — a
  refutation from the missing coins, not a result (pitfall (c)); every `NeedsOmegaTime` row holds
  **vacuously** (`Proofs.…_vacuous`, pitfall (e)); the generated `QuestionT` row (row 3) holds,
  but the row has dropped the precondition "deterministic algorithms" and holds in the generated
  model only because the engine has no coins, so it is booked as restricted.

There is **no degenerate witness** here (pitfall (b)/(d)): every team of the family has `k ≥ 2`
robots (`TeamOk .any`), and two robots *may* start on one point, so the idle program of two
robots does not solve every instance of its team; in the `assembleT` model a program must
moreover cover every team at once.

---

## 1. The goal layer (unchanged)

`MobilityMatters/Survey/Scattering/Goal.lean` fixes the goal, its readings, the measures and the
defaults, and proves them non-vacuous and non-trivial.

| goal variant | the survey's words | the Lean definition | the variants that use it |
|---|---|---|---|
| scattering | "They must reach a configuration in which all positions are distinct, and stay there" | `Survey.Scattering.Scatters` (= `Specs.Scatters`) | `ssync-randomized`, `weak-multiplicity`, `async`, `async-weak`, `async-rigid-blind` |
| connectivity-preserving scattering | "Robots with limited visibility scatter without ever disconnecting their visibility graph" | `Survey.Scattering.ScattersPreservingVisibility V`, read from a connected start (`scatteringHolds (some V)`) | `limited` |

---

## 2. The model (5 Nov 2026)

| piece | where | what it does |
|---|---|---|
| `PlaneFamily.scattering` | `Assemble/Plane.lean` | the family's value of the assembler |
| `PlaneGoal.scatterRadius`, `scatteringGoal` | `Assemble/Plane.lean` | `none`: the plain goal; `some V`: the connectivity-preserving goal of radius `V` |
| `PlaneWorld.WellFormed`, branch `.scattering` | `Assemble/Plane.lean` | `True`: any start, multiplicities allowed; the pattern is not read |
| `scatteringHolds`, `scatteringFrom`; `PlaneGoal.holds`, `holdsRun`, `holdsRunFrom`, branch `.scattering` | `Assemble/Plane.lean` | the goal of the positions, and from a round (`scatteringHolds_of_from`, `scatteringFrom_mono`) |
| `assemble_instances_exist`, `assemble_starts_vary` | `Assemble/Plane.lean` | extended to the family |
| `model_ssync_randomized`, `model_weak_multiplicity`, `model_async`, `model_async_weak`, `model_async_rigid_blind`, `model_limited` | `Survey/Scattering/Models.lean` (generated) | the six models, on `assembleT` since 6 Nov 2026 (team from the instance, one uniform program; `model_<variant>_teamAt`); `model_<variant>_assumptions` checks the survey's assumptions |

**Faithfulness of the model (requirements).**

* **R1 (goal)**: the plain goal is the survey's statement (distinct positions, kept) and the
  specification of [Dieudonne2009Scatter] §2 (convergence and closure). Met.  **Caveat:**
  `Scatters` asks the robots to *stop* (`c t = c T` for `t ≥ T`); [Izumi2018Connectivity] §2.3
  ("robots can continue to change their positions") and the `SA_φ` algorithm of
  [Bramas2017RandomBit] (whose robots "never stop moving") only ask the configuration to stay
  scattered.  The goal is the family's, from `Goal.lean`; it is stricter than those sources.
* **R2 (starts)**: the starts may have multiplicities. Met (`WellFormed` is `True`; the
  co-located start is an instance, `Proofs.colocated_wellFormed`).
* **R3 (connected start for `limited`)**: [Izumi2018Connectivity] §2.2 asks "for any `t ≥ 0`,
  `G(t)` is connected", so the start is connected; the model reads the precondition in the goal
  (`(visibilityGraph V (c 0)).Connected → …`), so that the instances stay all the starts and the
  assembler's instance theorems are unchanged.  The radius is `V = 1`, the value of
  `visibility = limited` in `PLANE_AXES`.
* **R4 (randomness)**: **not met.** The robots of every variant may "flip coins in Compute"
  and the guarantees hold "with probability 1 or in expectation"; the engine draws no coins, and
  the state of an oblivious robot is `Unit`.  Every upper-bound row is therefore false in the
  generated model, by the shape (§3).
* **R5 (the scheduler, the frames, non-rigid moves, transparency)**: as for the other plane
  families.  **Caveat:** an ASYNC run of the assembler is a round run that is the trace of a fair
  asynchronous execution, so an ASYNC upper bound proved in the model would be an SSYNC-style
  result.  The paper's non-rigid moves of [Lechine2019Asynchronous] "may stop anywhere on the
  way" (a stronger adversary than `nonRigid 1`).
* **R6 (the size)**: `Model.size` of the plane assembler is the number of **distinct start
  positions**, not the number `n` of robots.  The bounds `O(log log n)` and `Ω(n)` of the
  family are about `n`; a co-located start has size `1` (pitfall (f), a measure that does not
  measure `n`).

---

## 3. The obligations

| # | variant | obligation | kind | statement in words | goal (Lean) | status |
|---|---|---|---|---|---|---|
| 1 | `ssync-randomized` | `obligation_Dieudonne2009Scatter_ssync_randomized_0` | result | `CoinRuns.SolvesAS .strong .unlimited (.nonRigid 1) (fun _ => 0) (fun _ _ => True) (∃ T, ∀ t ≥ T, IsScattered)`: one coin program (0 colours) that, from every start and against every fair SSYNC adaptive adversary without crashes, is eventually always scattered with probability 1 ([Dieudonne2009Scatter] Thm 5 p.5; `Assemble/Plane/ProbabilisticGoal.lean`) | `IsScattered` (coin runs) | PROVED (`SsyncRandomizedCoins.obligation_Dieudonne2009Scatter_ssync_randomized_0_at_model`; by the program `prog`, which reads the whole coin tape, not Procedure SP of the paper) — hub task 6294, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — 8 Dec 2026 (hub task #392 2b): restated on the coin runs; the row does not read the generated model. Earlier: STATED ONLY as `ClaimT` on every team (model generated; false by the shape, no coins); that historical reading stays refuted, written out, in `Proofs.not_obligation_Dieudonne2009Scatter_ssync_randomized_0_shape` and `Rows.SsyncRandomizedRemaining`, not a result |
| 2 | `ssync-randomized` | `obligation_Clement2010Cost_ssync_randomized_1` | result | `0` colours, `O(1)` time ([Clement2010Cost]; the survey's time is *expected* rounds, the model's is a uniform worst-case bound) | `Scatters` | STATED ONLY (model generated; **false by the shape**: `Proofs.not_obligation_Clement2010Cost_ssync_randomized_1_shape`; also a statement defect: "expected" is not in the row) |
| 3 | `ssync-randomized` | `obligation_lb_Dieudonne2009Scatter_ssync_randomized_0` | lower bound | `QuestionT` on every team (`Bound.finite`): no program, uniform across teams, meets the goal in every instance it admits (the precondition "deterministic algorithms" is dropped) | `Scatters` | PROVED (`Proofs.obligation_lb_Dieudonne2009Scatter_ssync_randomized_0_holds`) — relabelled by the coordinator 26 Dec 2026: the source's precondition is "deterministic algorithms", and every program of the model is deterministic, so the row says what Lemma 1 says. Caveat: it says nothing about programs with coins, although the variant is `ssync-randomized`; not vacuous (`Proofs.deterministic_goal_met`, over the deterministic twin). Earlier: proved (DETERMINISTIC ONLY: holds in the generated model because the engine has no coins; the row drops the precondition) — `Proofs.obligation_lb_Dieudonne2009Scatter_ssync_randomized_0_holds`; the faithful statement, with the precondition and the paper's adversary, over the deterministic twin: `Proofs.deterministic_impossible`, non-vacuous by `Proofs.deterministic_goal_met` |
| 4 | `ssync-randomized` | `obligation_optimal_colours_ssync_randomized` | optimality | the upper half, stated as row 1 on the coin runs (a coin program has a trivial light: `0` colours); the lower half is vacuous at `0` colours | `IsScattered` (coin runs) | PROVED (`SsyncRandomizedCoins.obligation_optimal_colours_ssync_randomized_at_model`) — hub task 6294, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — 8 Dec 2026 (hub task #392 2b; `TightnessLedger.json`: upper half). Earlier: STATED ONLY as `ColourComplexityIsT M 0 Bound.finite` (model generated; false by the shape); that historical reading stays refuted, written out, in `Proofs.not_obligation_optimal_colours_ssync_randomized_shape` and `Rows.SsyncRandomizedRemaining` |
| 5 | `ssync-randomized` | `obligation_optimal_time_ssync_randomized_upper` | optimality | the same statement as row 2 | `Scatters` | STATED ONLY (model generated; **false by the shape**: `Proofs.not_obligation_optimal_time_ssync_randomized_shape`) |
| 6 | `weak-multiplicity` | `obligation_Bramas2017RandomBit_weak_multiplicity_0` | result | `0` colours, time `O(log log team)`, `team` the number of robots ([Bramas2017RandomBit] Corollary 4.1, expected rounds, bit-optimal) | `Scatters` | PROVED (`WeakMultiplicityCoins.obligation_Bramas2017RandomBit_weak_multiplicity_0_at_model`) — hub task 7061, accepted 25 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: on the coin model `WeakMultiplicityCoinModel.model_weak_multiplicity_coins`, in expected SSYNC epochs, by our version of Algorithm 2. Earlier, on the generated model without coins: STATED ONLY (model generated; **false by the shape**: `Proofs.not_obligation_Bramas2017RandomBit_weak_multiplicity_0_shape`; `size` is not `n` (R6)) |
| 21 | `weak-multiplicity` | `obligation_lb_Bramas2017RandomBit_weak_multiplicity_0` | lower bound | not `O(1)`: no coin program with finitely many destinations for each view has a constant bound on the expected epochs for every team, start and fair SSYNC adversary ([Bramas2017RandomBit] Theorem 4.1, p.14); generated since 25 Dec 2026 (hub task 66) | `IsScattered` (coin runs) | PROVED (`WeakMultiplicityLower.obligation_lb_Bramas2017RandomBit_weak_multiplicity_0_at_model`) — hub task 7062, accepted 25 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit') |
| 7 | `weak-multiplicity` | `obligation_lb_Bramas2017RandomBit_weak_multiplicity_1` | lower bound | `NeedsOmegaTimeT (M.onPrograms programs) (log log size)`: every solver in the class takes `Ω(log log size)` epochs on some large instances; the precondition "bit-optimal algorithms" is in the statement since 6 Nov 2026, as a class of programs supplied by the binding (`PROGRAM_CLASS` of `scripts/formalize.py`; the model counts no random bits, so the class is not defined) | `Scatters` | PROVED (`WeakMultiplicityCoinBits.obligation_lb_Bramas2017RandomBit_weak_multiplicity_1_at_model`) — hub task 7061, accepted 25 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: on the coin model, for the class `BitOptimal` (expected bits `O(n log n)` over fair FSYNC runs, a larger class than the paper's); the class has a solver (`bitOptimal_programsMet`). Earlier, on the generated model without coins: VACUOUS — 6 Nov 2026: no algorithm of the model solves every instance, so the bound holds for every class (`Proofs.obligation_lb_Bramas2017RandomBit_weak_multiplicity_1_vacuous`, from `…_vacuous_all` by `NeedsOmegaTimeT.onPrograms`) |
| 8 | `weak-multiplicity` | `obligation_optimal_colours_weak_multiplicity` | optimality | `ColourComplexityIsT M 0 Bound.finite` | `Scatters` | PROVED (`WeakMultiplicityCoins.obligation_optimal_colours_weak_multiplicity_at_model`) — hub task 7061, accepted 25 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: on the coin model; the lower half is empty at 0 colours. Earlier, on the generated model without coins: STATED ONLY (model generated; **false by the shape**: `Proofs.not_obligation_optimal_colours_weak_multiplicity_shape`) |
| 9 | `weak-multiplicity` | `obligation_optimal_time_weak_multiplicity` | optimality | `ThetaBoundTimeT (M.onPrograms programs)` on every team: rows 6 and 7 together, among the bit-optimal programs (the survey's note; the class is in the statement since 6 Nov 2026) | `Scatters` | PROVED (`WeakMultiplicityCoinBits.obligation_optimal_time_weak_multiplicity_at_model`) — hub task 7061, accepted 25 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: on the coin model, for the class `BitOptimal` of row 7. Earlier, on the generated model without coins: STATED ONLY (model generated; **false by the shape** through row 6, for every class: `Proofs.not_obligation_optimal_time_weak_multiplicity_shape`, by `ClaimT.of_onPrograms`) — 6 Nov 2026 |
| 10 | `async` | `open_async_scattering_0` | open question | scattering in ASYNC without multiplicity detection ([Bramas2016Probabilistic], [Bramas2017RandomBit], [Lechine2019Asynchronous]) | — | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True`; earlier: STATED ONLY (placeholder `True`; model generated. In the generated model no algorithm scatters every instance, `Proofs.async_no_solver` — the deterministic fact, not an answer to the randomized question) |
| 11 | `async-weak` | `obligation_Lechine2019Asynchronous_async_weak_0` | result | `0` colours, finite time ([Lechine2019Asynchronous] Algorithm 3, Theorem 4, randomized) | `Scatters` | PROVED (`AsyncWeakDense.obligation_Lechine2019Asynchronous_async_weak_0_at_model`) — hub task 7070, accepted 25 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: on the coin model `AsyncWeakCoinModel.model_async_weak_coins`, over its scheduler class `Allowed` (the scheduler does not read raw coin tapes), by our algorithm with dense directions, not by Algorithm 3 of the source. Theorem 4 of the source fails for line 12 of Algorithm 3 as printed (`AsyncWeakCoins.theorem4_printed_fails`, hub task 7066); with line 12 repaired it is open (`AsyncWeakCoins.Theorem4Repaired`). Earlier, on the generated model without coins: STATED ONLY (model generated; **false by the shape**: `Proofs.not_obligation_Lechine2019Asynchronous_async_weak_0_shape`) |
| 12 | `async-weak` | `obligation_optimal_colours_async_weak` | optimality | `ColourComplexityIsT M 0 Bound.finite` | `Scatters` | PROVED (`AsyncWeakDense.obligation_optimal_colours_async_weak_at_model`) — hub task 7070, accepted 25 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: on the coin model, over the schedulers of row 11, by our algorithm; the lower half is empty at 0 colours. Earlier, on the generated model without coins: STATED ONLY (model generated; **false by the shape**: `Proofs.not_obligation_optimal_colours_async_weak_shape`) |
| 13 | `async-weak` | `open_async_weak_scattering_0` | open question | bound the expected time of ASYNC scattering with weak multiplicity detection | — | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True`; earlier: STATED ONLY (placeholder `True`; model generated) |
| 14 | `async-rigid-blind` | `obligation_Lechine2019Asynchronous_async_rigid_blind_0` | result | `0` colours, time `O(2^(2 size²))`; until 25 Dec 2026 the generator read the survey's `O(2^{2n²})` as `(2^2) * (size^2)` (hub task 884) | `Scatters` | PROVED (`AsyncRigidBlindCoins.obligation_Lechine2019Asynchronous_async_rigid_blind_0_at_model`) — hub task 7065, accepted 25 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: on the coin model `AsyncRigidBlindCoinModel.model_async_rigid_blind_coins`, for schedulers that do not read raw coin tapes (`SeesConfigurations`); the destinations lie on a circle that encloses the robot (Theorem 5 for every circle is STATED ONLY). Earlier, on the generated model without coins: STATED ONLY (model generated; **false by the shape**: `Proofs.not_obligation_Lechine2019Asynchronous_async_rigid_blind_0_shape`; **statement defect**: the exponential bound is misread as a polynomial one) |
| 15 | `async-rigid-blind` | `obligation_optimal_colours_async_rigid_blind` | optimality | `ColourComplexityIsT M 0 Bound.finite` | `Scatters` | PROVED (`AsyncRigidBlindCoins.optimal_colours_async_rigid_blind_at_model`) — hub task 7065, accepted 25 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: on the coin model, for schedulers that do not read raw coin tapes (`SeesConfigurations`); the lower half is empty at 0 colours. Earlier, on the generated model without coins: STATED ONLY (model generated; **false by the shape**: `Proofs.not_obligation_optimal_colours_async_rigid_blind_shape`) |
| 16 | `async-rigid-blind` | `open_async_rigid_blind_scattering_0` | open question | is there a polynomial bound on the expected time of blind rigid ASYNC scattering? | — | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True`; earlier: STATED ONLY (placeholder `True`; model generated) |
| 17 | `limited` | `obligation_Izumi2018Connectivity_limited_0` | result | `0` colours, finite time (the bound `O(min{n, g² + log n})` was not read off) | `ScattersPreservingVisibility` | PROVED (`LimitedCoins.obligation_Izumi2018Connectivity_limited_0_at_model`) — hub task 7063, accepted 25 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: on the coin model `LimitedCoinModel.model_limited_coins`, rigid moves; the time is proved finite, with expected `O(n^2)` (`claimT_quadratic`). The bounds `O(n)` and `O(min{n, D^2 + log n})` of the paper are STATED ONLY; its Corollary 2 is false (`corollary2_fails`). Earlier, on the generated model without coins: STATED ONLY (model generated; **false by the shape**: `Proofs.not_obligation_Izumi2018Connectivity_limited_0_shape`; the co-located start is connected, so the precondition R3 does not exclude it) |
| 18 | `limited` | `obligation_lb_Izumi2018Connectivity_limited_0` | lower bound | `NeedsOmegaTimeT M size`: every solver takes `Ω(size)` epochs on some large instances | `ScattersPreservingVisibility` | PROVED (`LimitedLinearLower.obligation_lb_Izumi2018Connectivity_limited_0_at_model`) — hub task 7085, accepted 25 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: on the coin model `LimitedCoinModel.model_limited_coins`, with `c = 6`; the bad schedule is FSYNC, not the round-robin order printed in the paper, and three gaps of the printed proof of Theorem 3 (p. 49) are repaired. Earlier, on the generated model without coins: VACUOUS (no solver: `Proofs.obligation_lb_Izumi2018Connectivity_limited_0_vacuous`) |
| 22 | `limited` | `obligation_lb_Izumi2018Connectivity_limited_1` | lower bound | `Ω(g^2)`, `g` the diameter of the visibility graph at the start: one start and one unit-frame SSYNC schedule for every conservative coin program and all coins ([Izumi2018Connectivity] Theorem 4, p.51); generated since 25 Dec 2026 (hub task 66) | `IsScattered` (coin runs) | PROVED (`LimitedLower.obligation_lb_Izumi2018Connectivity_limited_1_at_model`) — hub task 7064, accepted 25 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: the time is the time until the robots are scattered, and the start has several robots at the origin; the configuration printed in the paper gives no such bound. |
| 19 | `limited` | `obligation_optimal_colours_limited` | optimality | `ColourComplexityIsT M 0 Bound.finite` | `ScattersPreservingVisibility` | PROVED (`LimitedCoins.obligation_optimal_colours_limited_at_model`) — hub task 7063, accepted 25 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: on the coin model; the lower half is empty at 0 colours. Earlier, on the generated model without coins: STATED ONLY (model generated; **false by the shape**: `Proofs.not_obligation_optimal_colours_limited_shape`) |
| 20 | `limited` | `obligation_optimal_time_limited_lower` | optimality | the same statement as row 18 ("optimal within conservative algorithms") | `ScattersPreservingVisibility` | PROVED (`LimitedLinearLower.obligation_optimal_time_limited_lower_at_model`) — hub task 7085, accepted 25 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: on the coin model `LimitedCoinModel.model_limited_coins`, with `c = 6`; the bad schedule is FSYNC, not the round-robin order printed in the paper, and three gaps of the printed proof of Theorem 3 (p. 49) are repaired. Earlier, on the generated model without coins: VACUOUS (no solver: `Proofs.obligation_optimal_time_limited_vacuous`) |

**Not stated (no definition in `Claims.lean`, so no row):** the colour and time optimality
of `async`, and the time optimality of `async-weak` and `async-rigid-blind` (recorded as unknown).

---

## 4. The open rows, ranked by value per effort

| rank | rows | what it takes | value | effort |
|---|---|---|---|---|
| 1 | 3 | **done** over the deterministic twin (`Proofs.deterministic_impossible`, non-vacuous); to book the generated row unrestricted, `scripts/formalize.py` must carry the precondition (a `deterministic` model of the variant, or a `QuestionOn` over the deterministic programs), and the randomized engine must exist so that the row is not true by the shape | high: the family's founding impossibility | small for the statement (generator), but the booking also needs rank 2 |
| 2 | 1, 2, 4–6, 8, 9, 11, 12, 14, 15, 17, 19 | **a randomized engine for the plane**: a coin tape per robot and per activation, read by *Compute* (`PlaneProgram.compute` with a coin argument; `planeState` stays `Unit` for oblivious robots), an adversary that does not see future coins (a strategy on histories), the product Bernoulli measure on the tapes, and the goal "with probability 1" (`μ {coins | run scatters} = 1` for every strategy) and the time "in expectation" | very high: it is what makes 13 rows stateable at all | high (assembler + framework; the claim shapes `Claim`/`ColourComplexityIs` need a probabilistic `Solves`) |
| 3 | 1, 4, 5 (after rank 2) | [Dieudonne2009Scatter]'s algorithm for **two robots** under FSYNC/SSYNC with strong multiplicity (a co-located pair: each robot moves with probability ½; the pair separates with probability 1 by the second Borel–Cantelli lemma) — the first non-degenerate solver | high | medium, once rank 2 exists |
| 4 | 2, 6, 7, 9, 14, 18, 20 | statement fixes in `scripts/formalize.py`/the assembler: `size` = number of robots for this family (R6); "expected" time; `O(2^{2n²})` (row 14); the preconditions of rows 7 ("bit-optimal") and 20 ("conservative") | medium | small each |
| 5 | 17–20 | the goal reading of R1: Izumi's scattering does not ask the robots to stop; a non-terminating reading (`∃ T, ∀ t ≥ T, injective (c t)`) for `limited` | medium | small (one `PlaneGoal` field and the goal lemmas) |
| — | 10, 13, 16 | open questions of the survey (placeholder `True`) | — | — |

---

## 5. The assumptions of each variant, and where they are realised

The axes of each model are in `Survey/Scattering/Models.lean` (`axes_<variant>`): `body = point`
(`PlaneBody.holds`: `Plane.PointConfig`), `scheduler` (`PlaneScheduler.holdsRun`:
`Schedule.IsSSync`, the fair ASYNC trace `PlaneAsync.holdsRun`), `memory = oblivious` (the
default; `Common.LightConstraint`), `frames = none` (the default; `Common.FramesAllowed`),
`movement` (non-rigid with `δ = 1` by default, `rigid` for `async-rigid-blind`), `multiplicity`
(`strong`, `weak`, or `none` by default for `async` and `limited`), `visibility` (`unlimited`, or
`limited 1` by default for `async-rigid-blind` and `limited`), `opacity = transparent` (the
*Look* of `Plane/LCM.lean`), `faults = none` (`NoFaults`), `algorithm = randomized`
(`PlaneRandomness.holds .randomized = True`; **no coins**, R4).

---

## 6. Notes for the main session

* **Count.** 22 generated identifiers: 19 `obligation_…` (10 results-or-lower-bounds rows 1–3,
  6, 7, 11, 14, 17, 18, 21, 22; the `optimal_…` rows 4, 5, 8, 9, 12, 15, 19, 20) and 3 `open_…` (rows
  10, 13, 16).  Dashboard classes of 6 Nov 2026: 1 restricted (row 3), 3 vacuous (rows 7, 18,
  20), 16 stated; the table of §3 has the present ones.
* **6 Nov 2026 switch.** No import changes: `Models`, `Proofs` and `TeamShapes` of the family
  are already imported by `MobilityMatters.lean`.
* **Imports to add** to `MobilityMatters.lean` (not this worker's file; done):
  `MobilityMatters.Survey.Scattering.Models` and `MobilityMatters.Survey.Scattering.Proofs`
  (the goal file is already imported, through the assembler).
* **Axioms.** Every declaration of `Proofs.lean` and the new assembler lemmas depend on
  `propext`, `Classical.choice` and `Quot.sound` at most (`#print axioms`, checked).

[Dieudonne2009Scatter]: https://arxiv.org/abs/cs/0701179
[Clement2010Cost]: https://arxiv.org/abs/0807.1753
[Bramas2016Probabilistic]: https://arxiv.org/abs/1508.03714
[Bramas2017RandomBit]: https://doi.org/10.1142/S0129054117500083
[Izumi2018Connectivity]: https://doi.org/10.1016/j.tcs.2018.04.047
[Lechine2019Asynchronous]: https://arxiv.org/abs/1905.09177
