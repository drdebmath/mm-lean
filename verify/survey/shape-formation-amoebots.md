# Shape formation in programmable matter: the status of the family's obligations

The survey's family `shape-formation-amoebots` (programmable matter) has **4 variants**
and **13 obligations**, all of them recorded in
`MobilityMatters.Formalization.Claims.shape_formation_amoebots` (generated from
`../MobilityMatters/data/problems/shape-formation-amoebots.json` by
`scripts/formalize.py`), plus **3 open questions**.

The **goal** of the family, once, and its two measures (`time`, `moves`), are
formalised in `MobilityMatters/Survey/ShapeFormationAmoebots/Goal.lean`:

| goal variant | the survey's words | the Lean definition | the variants that use it |
|---|---|---|---|
| shape formation | "the particles must reach a configuration forming a given **target shape**" | `MobilityMatters.Survey.ShapeFormationAmoebots.Goal` (the spec predicate `MobilityMatters.Specs.FormsShape`, tagged `-- problem: shape-formation-amoebots`) | `deterministic`, and the instance goal of `universal` |
| universal shape formation | "**Any shape** made of a constant number of triangles" | `MobilityMatters.Survey.ShapeFormationAmoebots.GoalEveryShape` | no model reads it: the generated model of `universal` reads the family goal (hub task 317, E6); a per-variant goal is #1406 |
| line formation | "The target shape is a **line**" | `MobilityMatters.Survey.ShapeFormationAmoebots.GoalLine` | `silbot-chirality`, `silbot-line` |

The measures: `Survey.ShapeFormationAmoebots.FormationTime` (the round at which the
particles first form the target shape, the time of first success of
`MobilityMatters.Common.Goals`) and `Survey.ShapeFormationAmoebots.Moves` (the
number of expansions and contractions of an execution, `roundMoves` and
`movesUpTo` below it).  The particles of the amoebot model are **silent**, so the
model has no colours.

The docstring of `Goal.lean` has the table that says, for each of the 4 variants,
which Lean component realises each of its assumptions, and which components are
still **PENDING**.

## Status

| status | meaning |
|---|---|
| **PENDING model** | the obligation cannot be stated over a concrete model yet, because the model of its variant does not exist: the family has no model at all (the `<Variant>.lean` files of `MobilityMatters/Survey/ShapeFormationAmoebots/` are missing, and the assembler of the matter model, `MobilityMatters/Assemble/Matter.lean`, does not exist). |

**Every row below is PENDING model**: no variant of the family has a model yet, so no
obligation can be discharged here.  (This file never writes *STATED ONLY*: the
obligations of this family are not merely stated, they are not yet stateable.)

**The next step for every row** is the same: write
`MobilityMatters/Survey/ShapeFormationAmoebots/<variant>.lean`, with
`model_<variant> : Formalization.Model` assembled from the components of the variant's
axis values (the table in the docstring of `Goal.lean` says which ones), and then
state the obligation there as `stmt_…`, or prove it.

## The obligations

| # | variant | obligation | kind | paper | the bounds of the survey | goal (Lean) | status | note |
|---|---|---|---|---|---|---|---|---|
| 1 | `deterministic` | `obligation_DiLuna2020Shape_deterministic_0` | `Claim` | [DiLuna2020Shape] | time: O(n²) | `Goal` | NOT STATED (hub task 316, coordinator 2b 25 Nov 2026: E1 (no messages in the matter engine) and D2 (the goal is a translate, the paper's shapes are equivalent up to rotation, reflection and isotropic scaling); reason in `scripts/formalize.py` RESULT_NOT_STATED) | the model of the variant does not exist; the **round index** of an asynchronous schedule is PENDING (`MobilityMatters/Common/Goals.lean`) |
| 2 | `deterministic` | `obligation_DiLuna2020Shape_deterministic_0_moves` | `Claim` | [DiLuna2020Shape] | moves: O(n²) | `Goal` | NOT STATED (hub task 316, coordinator 2b 25 Nov 2026: E1 and D2, as the time row of the same result; reason in `scripts/formalize.py` RESULT_NOT_STATED) | the same result, stated for the second time-like measure of the family; the model has one time measure, so the model of the variant must choose which of the two it carries (see the docstring of `Goal.lean`) |
| 3 | `deterministic` | `obligation_lb_DiLuna2020Shape_deterministic_0` | lower bound | [DiLuna2020Shape] | moves: at least Ω(n²) | `Goal` | PENDING model | the model of the variant does not exist; the precondition "some initial configurations and shapes" is not an axis value of the variant, so it is a precondition of the obligation; restatement approved (hub task 316: `NeedsOmegaTimeT M.onMoves (size^2) compactEdge`, contracted block start and an edge target, CONDITIONAL on E1), waits on the D2 goal (`GoalEquiv`) in the model; not booked |
| 4 | `deterministic` | `obligation_optimal_moves_deterministic` | tightness | — | moves: tight (Θ(n²)) | `Goal` | NOT STATED (hub task 316, coordinator 2b 25 Nov 2026: the upper half (Thm 9) is not stated (E1, D2); the lower half is row 3; reason in `scripts/formalize.py` RESULT_NOT_STATED) | the model of the variant does not exist; the tightness is on the measure `moves` |
| 5 | `universal` | `obligation_Derakhshandeh2016Universal_universal_0` | `Claim` | [Derakhshandeh2016Universal] | time: O(√n) | the family goal (not `GoalEveryShape`) | **NOT STATED** (25 Nov 2026, hub task 317, `RESULT_NOT_STATED`): E1, and TB1 (engine finding: a matter program cannot read the target, so the generated `ClaimT` is false over the model; scratch `T317.claimT_false`). Restatement after #1406: per base shape S, `∃ n₀, ClaimTOn M (P_S ∧ n ≥ n₀)`, CONDITIONAL on #144 | the model exists (`Models/Universal.lean`, model notes U1-U6, TB1); earlier: the model of the variant does not exist; the **randomized engine** (the coins of the particles) is PENDING (`MobilityMatters/Common/Round.lean`); the precondition "a well-initialised configuration" is a precondition of the obligation |
| 6 | `universal` | `obligation_lb_Derakhshandeh2016Universal_universal_0` | lower bound | [Derakhshandeh2016Universal] | time: at least Ω(√n) | the family goal (not `GoalEveryShape`) | **NOT STATED** (25 Nov 2026, hub task 317): true over the model only vacuously (TB1; scratch `T317.needsOmega_vacuous`). Restatement after #1406: per base shape S that is not a triangle, `∀ n₀, NeedsOmegaTimeT M (√size) (P_S ∧ n ≥ n₀)` | the model exists (`Models/Universal.lean`); earlier: the model of the variant does not exist; the precondition "when the shape differs from the initial configuration" is a precondition of the obligation |
| 7 | `universal` | `obligation_optimal_time_universal` | tightness | — | time: tight (Θ(√n)) | the family goal (not `GoalEveryShape`) | **NOT STATED** (25 Nov 2026, hub task 317): its upper half is false and its lower half vacuous (TB1); TightnessLedger `halves: none` | the model exists (`Models/Universal.lean`); earlier: the model of the variant does not exist; the tightness is on the measure `time` |
| 8 | `silbot-chirality` | `obligation_optimal_moves_silbot_chirality` | `Question` | [Navarra2023Line] | moves: impossible | `GoalLine` | PROVED (`RowsSilbotChirality.obligation_optimal_moves_silbot_chirality_proved`) — exact bound statement; caveat: the impossibility; no bound is claimed — hub task 6101, accepted 22 Dec 2026 | model `model_silbot_chirality`; the impossibility is [Navarra2023Line], Theorem 1 |
| 9 | `silbot-chirality` | `obligation_optimal_time_silbot_chirality` | `Question` | [Navarra2023Line] | time: impossible | `GoalLine` | PROVED (`RowsSilbotChirality.obligation_optimal_time_silbot_chirality_proved`) — exact bound statement; caveat: the impossibility; no bound is claimed — hub task 6101, accepted 22 Dec 2026 | model `model_silbot_chirality`; the impossibility is [Navarra2023Line], Theorem 1 |
| 10 | `silbot-line` | `obligation_Navarra2023Line_silbot_line_0` | `Claim` | [Navarra2023Line] | moves: O(n²) | `GoalLine` | PROVED (`SilbotLineWRain.obligation_Navarra2023Line_silbot_line_0_proved`) — hub task 951, accepted 2 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (hub task 145 2b, 29 Nov 2026: stated over the SILBOT model `Silbot.model _ Silbot.lineReading`, with the 2-hop view and the SILBOT body, so L2 and L3 are resolved; the moves are `Silbot.work`, expansions plus contractions; earlier NOT STATED by the hub task 316 2b of 25 Nov 2026) | the model of the variant does not exist; the **2-hop view** of SILBOT is PENDING (`MobilityMatters/Matter/LCM.lean`) |
| 11 | `silbot-line` | `obligation_Navarra2025Scattering_silbot_line_1` | `Claim` | [Navarra2025Scattering] | moves: finite | `GoalLine` | PROVED (`SilbotLineWRain.obligation_Navarra2025Scattering_silbot_line_1_proved`) — hub task 951, accepted 2 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (hub task 145 2b, 29 Nov 2026: as row 10, over the SILBOT model; the survey's "immovable obstacles" belong to scattering, not line formation; earlier NOT STATED by the hub task 316 2b of 25 Nov 2026) | the model of the variant does not exist; the journal version adds configurations with immovable obstacles and scattering, which the model of the variant does not have yet |
| 12 | `silbot-line` | `obligation_lb_Derakhshandeh2015Leader_silbot_line_0` | lower bound | [Derakhshandeh2015Leader] | moves: at least Ω(n²) | `ExecGoalAxisLine` | PROVED (`LineWorkLower.obligation_lb_Derakhshandeh2015Leader_silbot_line_0`, over the SILBOT model of the hub task 145 2b, 29 Nov 2026: the Lemma 7 argument on SILBOT steps, `LineWorkLower.SilbotRow.axis_work_lower`, constant 32, block start; non-vacuity `LineWorkLower.stay_meets_line`) — earlier: `LineWorkLower.lb_axis` over the old engine (hub task 316, 25 Nov 2026: over the variant's own goal `ExecGoalAxisLine`, a contracted line on any axis, Navarra2023Line Def. 2) — earlier: hub task 138, accepted 18 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'), over the family goal `GoalLine` | the model of the variant does not exist; the preconditions ("Lemma 7: a compact start of diameter at most 2√n+2 must become a line"; "holds for any algorithm") are preconditions of the obligation |
| 13 | `silbot-line` | `obligation_optimal_moves_silbot_line` | tightness | — | moves: tight (Θ(n²)) | `GoalLine` | NOT STATED (kept gated by the hub task 145 2b, 29 Nov 2026: the model is the SILBOT engine's, but its moves `Silbot.work` count expansions and contractions while the source counts movements, and `work ≤ 2·movements + n` is not proved (`Silbot.movements_le_work` gives only the lower direction); the lower half is row 12, proved; reason in `scripts/formalize.py` RESULT_NOT_STATED; earlier hub task 316: L2, L3) | the model of the variant does not exist; the tightness is on the measure `moves` |
| 14 | `silbot-chirality` | `open_silbot_chirality_shape_formation_amoebots_0` | open question | [Navarra2023Line] | — | `GoalLine` | PENDING model | "Is line formation solvable in SILBOT when particles share just one direction instead of the full orientation?"; the question does not name a measure the model can state, so it is recorded as text only |
| 15 | `silbot-line` | `open_silbot_line_shape_formation_amoebots_0` | open question | [Navarra2023Line] | — | `GoalLine` | PENDING model | "Does 1-hop visibility suffice for line formation in SILBOT?"; the question does not name a measure the model can state, so it is recorded as text only |
| 16 | `silbot-line` | `open_silbot_line_shape_formation_amoebots_1` | open question | [Navarra2023Line] | — | `GoalLine` | PENDING model | "Which other shapes can SILBOT particles form?"; the question does not name a measure the model can state, so it is recorded as text only |

Rows 1–13 are the **13 obligations** of the family; rows 14–16 are the **open
questions** of the survey for the family.

## The bounds that the generator kept as text

Three records of the survey are recorded in `Claims.shape_formation_amoebots` as
comments only, because the model cannot state them (the generator's audit is in
`verify/survey/00-generator.md`):

| bound | variant | paper | why there is no proposition |
|---|---|---|---|
| time: impossible | `silbot-chirality` | [Navarra2023Line], Theorem 1 | the bound is recorded as *impossible* under preconditions the model cannot state (a symmetric initial configuration, a synchronous adversary); the impossibility itself is stated by the two `Question` obligations of rows 8 and 9 |
| time: unknown | `deterministic` | — | the survey records no time lower bound for the variant, so there is no tightness to state |
| moves: unknown | `universal` | — | the survey records no bound on the moves of the variant, so there is no tightness to state |

## What is missing, in one place

* the **variant models**: `MobilityMatters/Survey/ShapeFormationAmoebots/<variant>.lean`,
  one per variant, each with `model_<variant> : Formalization.Model`; nothing of the
  family is stated over a model yet;
* the **assembler of the matter model**, from which the models of the variants are
  built: PENDING, `MobilityMatters/Assemble/Matter.lean`;
* the **randomized engine**: the coins of the particles and the probability semantics
  of the guarantees of the variant `universal` ("with probability 1"): PENDING,
  `MobilityMatters/Common/Round.lean`;
* the **2-hop view** of SILBOT ([DAngelo2020Silent]): the amoeba system's `AmpView` sees
  the six neighbours of the head, one hop: PENDING, `MobilityMatters/Matter/LCM.lean`;
* the **non-atomic actions** of the weak scheduler of SILBOT: the rounds of the engine
  of `Common/Round.lean` are atomic: PENDING, `MobilityMatters/Common/Round.lean`;
* the **round index**: the paper's round is "a span of time in which each particle is
  activated at least once" ([DiLuna2020Shape], §2), which the engine of
  `Common/Round.lean` does not induce on its own: PENDING,
  `MobilityMatters/Common/Goals.lean`.

The measures that are in place: the round-based time measure `FormationTime`
(`Goal.lean`, built on `FirstTime` of `Common/Goals.lean`) and the work measure
`Moves` (`Goal.lean`, built on `roundMoves` and `movesUpTo`).

## What is proved

Only the *goal* and its *measures*, in
`MobilityMatters/Survey/ShapeFormationAmoebots/Goal.lean`:

* the goal of the family **is** the spec predicate `Specs.FormsShape`
  (`goal_iff_specs`), and it implies the temporal goal of `Common/Goals.lean`
  "from some round on the configuration is a translate of the target shape"
  (`goal_imp_eventuallyForever`);
* the readings are ordered: the goal of an instance gives the goal of the family
  (`instanceGoal_imp_goal`), the goal of the variant `universal` gives the goal of
  each of its instances (`goalEveryShape_imp_goal`), and the goal of the SILBOT
  variants is the goal of the family on a line target (`goalLine_iff_goal`);
* the goal on an execution of the Look–Compute–Move engine: `ExecGoal`;
* the **time measure** `FormationTime` is the time of first success of
  `Common/Goals.lean`, with `formationTime_spec` and `formationTime_le`; the
  **moves measure** is `Moves`, with `roundMoves` (the moves of one round),
  `movesUpTo` (the moves of the first `T` rounds), `roundMoves_eq_zero_of_stopped`
  (no move is counted in a round in which no particle moves) and
  `movesUpTo_eq_of_stopped` (the moves of an execution that has stopped are counted
  once and for all);
* the **defaults** of the family: the assumptions the survey records for the four
  variants (`surveyAssumptions`, checked against the generated file by
  `surveyAssumptions_agree`), the level-0 values of the axes a variant does not
  record (`defaultsFor`), and the **standard values** of the family
  (`standardAssumptions`, checked by `standardAssumptions_agree`); the family
  ignores no axis (`ignoredAxes`, `ignoredAxes_empty`);
* the **sanity lemmas**: every goal of the family is satisfiable on a trivial
  instance -- the particles that start in the target shape and do not move
  (`goal_satisfiable`, `instanceGoal_satisfiable`, `goalLine_satisfiable`,
  `goalEveryShape_satisfiable`) -- and none of them is trivially true: the particles
  that all stand on one node never form a shape of two distinct nodes, and in
  particular never a line of two or more nodes (`goal_not_trivial`,
  `goalLine_not_trivial`, `goalEveryShape_not_trivial`).

No result of the survey is proved for this family yet.

[DiLuna2020Shape]: https://arxiv.org/abs/1705.03538
[Derakhshandeh2015Leader]: https://arxiv.org/abs/1503.07991
[Derakhshandeh2016Universal]: https://doi.org/10.1145/2935764.2935784
[Navarra2023Line]: https://arxiv.org/abs/2307.16731
[Navarra2025Scattering]: https://doi.org/10.1016/j.jpdc.2025.105129
[DAngelo2020Silent]: https://doi.org/10.1109/ACCESS.2020.3038174

## Rows added 6 Nov 2026

| Obligation | Variant | Statement in words | Status |
|---|---|---|---|
| `obligation_Derakhshandeh2016Universal_universal_0` | `universal` | The survey records shape formation amoebots [Derakhshandeh2016Universal] with $O(\sqrt n)$ time. | **NOT STATED** (25 Nov 2026, hub task 317, `RESULT_NOT_STATED`): E1, and TB1 (engine finding: a matter program cannot read the target, so the generated `ClaimT` is false over the model; scratch `T317.claimT_false`). Restatement after #1406: per base shape S, `∃ n₀, ClaimTOn M (P_S ∧ n ≥ n₀)`, CONDITIONAL on #144. |
| `obligation_DiLuna2020Shape_deterministic_0` | `deterministic` | The survey records shape formation amoebots [DiLuna2020Shape] with $O(n^2)$ time. | NOT STATED (hub task 316, coordinator 2b 25 Nov 2026: E1 (no messages in the matter engine) and D2 (the goal is a translate, the paper's shapes are equivalent up to rotation, reflection and isotropic scaling); reason in `scripts/formalize.py` RESULT_NOT_STATED) |
| `obligation_DiLuna2020Shape_deterministic_0_moves` | `deterministic` | The survey records shape formation amoebots [DiLuna2020Shape] with $O(n^2)$ moves. | NOT STATED (hub task 316, coordinator 2b 25 Nov 2026: E1 and D2, as the time row of the same result; reason in `scripts/formalize.py` RESULT_NOT_STATED) |
| `obligation_Navarra2023Line_silbot_line_0` | `silbot-line` | The survey records shape formation amoebots [Navarra2023Line] with $O(n^2)$ moves. | PROVED (`SilbotLineWRain.obligation_Navarra2023Line_silbot_line_0_proved`) — hub task 951, accepted 2 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (hub task 145 2b, 29 Nov 2026: stated over the SILBOT model `Silbot.model _ Silbot.lineReading`, with the 2-hop view and the SILBOT body, so L2 and L3 are resolved; the moves are `Silbot.work`, expansions plus contractions; earlier NOT STATED by the hub task 316 2b of 25 Nov 2026) |
| `obligation_Navarra2025Scattering_silbot_line_1` | `silbot-line` | The survey records shape formation amoebots [Navarra2025Scattering] with finite moves. | PROVED (`SilbotLineWRain.obligation_Navarra2025Scattering_silbot_line_1_proved`) — hub task 951, accepted 2 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (hub task 145 2b, 29 Nov 2026: as row 10, over the SILBOT model; the survey's "immovable obstacles" belong to scattering, not line formation; earlier NOT STATED by the hub task 316 2b of 25 Nov 2026) |
| `obligation_lb_Derakhshandeh2015Leader_silbot_line_0` | `silbot-line` | Survey lower bound [Derakhshandeh2015Leader] on the measure `moves`: at least \Omega(n^2). | PROVED (`LineWorkLower.obligation_lb_Derakhshandeh2015Leader_silbot_line_0`, over the SILBOT model of the hub task 145 2b, 29 Nov 2026: the Lemma 7 argument on SILBOT steps, `LineWorkLower.SilbotRow.axis_work_lower`, constant 32, block start; non-vacuity `LineWorkLower.stay_meets_line`) — earlier: `LineWorkLower.lb_axis` over the old engine (hub task 316, 25 Nov 2026: over the variant's own goal `ExecGoalAxisLine`, a contracted line on any axis, Navarra2023Line Def. 2) — earlier: hub task 138, accepted 18 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'), over the family goal `GoalLine` |
| `obligation_lb_Derakhshandeh2016Universal_universal_0` | `universal` | Survey lower bound [Derakhshandeh2016Universal] on the measure `time`: at least \Omega(\sqrt n). | **NOT STATED** (25 Nov 2026, hub task 317): true over the model only vacuously (TB1; scratch `T317.needsOmega_vacuous`). Restatement after #1406: per base shape S that is not a triangle, `∀ n₀, NeedsOmegaTimeT M (√size) (P_S ∧ n ≥ n₀)`. |
| `obligation_lb_DiLuna2020Shape_deterministic_0` | `deterministic` | Survey lower bound [DiLuna2020Shape] on the measure `moves`: at least \Omega(n^2). | PROVED (`DeterministicRemaining.obligation_lb_DiLuna2020Shape_deterministic_0`) — hub task 949, accepted 11 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — no proof found for the generated obligation. Hub task 316: restatement approved (`NeedsOmegaTimeT M.onMoves (size^2) compactEdge`, contracted block start and an edge target, CONDITIONAL on E1), waits on the D2 goal (`GoalEquiv`) in the model; not booked. |
| `obligation_optimal_moves_deterministic` | `deterministic` | the measure `moves` of the variant "Deterministic, simply connected start, no chirality" is tight. $\Theta(n^2)$ moves. | NOT STATED (hub task 316, coordinator 2b 25 Nov 2026: the upper half (Thm 9) is not stated (E1, D2); the lower half is row 3; reason in `scripts/formalize.py` RESULT_NOT_STATED) |
| `obligation_optimal_moves_silbot_chirality` | `silbot-chirality` | the measure `moves` of the variant "SILBOT, chirality" is impossible. — | PROVED (`RowsSilbotChirality.obligation_optimal_moves_silbot_chirality_proved`) — exact bound statement; caveat: the impossibility; no bound on moves or rounds is claimed — hub task 6101, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked after the binding recheck). Earlier: STATED ONLY — no proof found for the generated obligation. |
| `obligation_optimal_moves_silbot_line` | `silbot-line` | the measure `moves` of the variant "SILBOT, full orientation" is tight. $\Theta(n^2)$ moves. | NOT STATED (kept gated by the hub task 145 2b, 29 Nov 2026: the model is the SILBOT engine's, but its moves `Silbot.work` count expansions and contractions while the source counts movements, and `work ≤ 2·movements + n` is not proved (`Silbot.movements_le_work` gives only the lower direction); the lower half is row 12, proved; reason in `scripts/formalize.py` RESULT_NOT_STATED; earlier hub task 316: L2, L3) |
| `obligation_optimal_time_silbot_chirality` | `silbot-chirality` | the measure `time` of the variant "SILBOT, chirality" is impossible. Unsolvable with chirality alone [Navarra2023Line]. | PROVED (`RowsSilbotChirality.obligation_optimal_time_silbot_chirality_proved`) — exact bound statement; caveat: the impossibility; no bound on moves or rounds is claimed — hub task 6101, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked after the binding recheck). Earlier: STATED ONLY — no proof found for the generated obligation. |
| `obligation_optimal_time_universal` | `universal` | the measure `time` of the variant "Universal shapes, sequential, randomized" is tight. $\Theta(\sqrt n)$. | **NOT STATED** (25 Nov 2026, hub task 317): its upper half is false and its lower half vacuous (TB1); TightnessLedger `halves: none`. |
| `open_silbot_chirality_shape_formation_amoebots_0` | `silbot-chirality` | Is line formation solvable in SILBOT when particles share just one direction instead of the full orientation [Navarra2023Line]? | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |
| `open_silbot_line_shape_formation_amoebots_0` | `silbot-line` | Does 1-hop visibility suffice for line formation in SILBOT [Navarra2023Line]? | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |
| `open_silbot_line_shape_formation_amoebots_1` | `silbot-line` | Which other shapes can SILBOT particles form [Navarra2023Line]? | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |

## Generator switch — 6 Nov 2026: the team comes from the instance

The models are now `Assemble.MatterTeam.assembleT` (`scripts/generate_models.py`, `MATTER_TEAM_FAMILIES`): an algorithm is one rule for every positive team, and the instance supplies the team (`model_<variant>_teamAt`); the number of particles is the team. The generated obligations are `ClaimT`, `NeedsOmegaTimeT`, `ThetaBoundTimeT`, `QuestionT` and `QuestionOnT` (`scripts/formalize.py`, `amoebot_team_shape`). The sources of the family ([DiLuna2020Shape], [Derakhshandeh2016Universal], [Navarra2023Line], [Navarra2025Scattering], [Derakhshandeh2015Leader]) are stated for every connected configuration of `n` particles, so the team class of every row is every admitted team (`Bound.finite`). No row of the family was booked before the switch, so no proof is rebound and no row changes status; the lower bounds stay unproved (a lower bound needs a uniform solver in the same model, and none exists for this family yet). The table below is the current status of every generated row; it supersedes the `PENDING model` cells above (the generated models of every variant exist, `Models.lean`).

| obligation | generated shape | team class | status |
|---|---|---|---|
| `obligation_DiLuna2020Shape_deterministic_0` | `ClaimT` | every admitted team (`Bound.finite`) | NOT STATED (hub task 316, coordinator 2b 25 Nov 2026: E1 (no messages in the matter engine) and D2 (the goal is a translate, the paper's shapes are equivalent up to rotation, reflection and isotropic scaling); reason in `scripts/formalize.py` RESULT_NOT_STATED) |
| `obligation_DiLuna2020Shape_deterministic_0_moves` | `ClaimT` | every admitted team (`Bound.finite`) | NOT STATED (hub task 316, coordinator 2b 25 Nov 2026: E1 and D2, as the time row of the same result; reason in `scripts/formalize.py` RESULT_NOT_STATED) |
| `obligation_lb_DiLuna2020Shape_deterministic_0` | `NeedsOmegaTimeT` | every admitted team (`Bound.finite`) | PROVED (`DeterministicRemaining.obligation_lb_DiLuna2020Shape_deterministic_0`) — hub task 949, accepted 11 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY. Hub task 316: restatement approved (`NeedsOmegaTimeT M.onMoves (size^2) compactEdge`, contracted block start and an edge target, CONDITIONAL on E1), waits on the D2 goal (`GoalEquiv`) in the model; not booked. Proof submitted 11 Dec 2026 (hub task 949: `obligation_lb_DiLuna2020Shape_deterministic_0` : `Claims.shape_formation_amoebots.obligation_lb_DiLuna2020Shape_deterministic_0_at_model`, MobilityMatters/Survey/ShapeFormationAmoebots/Rows/DeterministicRemaining.lean; independent automated review ok; coordinator acceptance pending; CONDITIONAL on E1, possibly vacuous). |
| `obligation_optimal_moves_deterministic` | `ThetaBoundTimeT` | every admitted team (`Bound.finite`) | NOT STATED (hub task 316, coordinator 2b 25 Nov 2026: the upper half (Thm 9) is not stated (E1, D2); the lower half is row 3; reason in `scripts/formalize.py` RESULT_NOT_STATED) |
| `obligation_Derakhshandeh2016Universal_universal_0` | — (withdrawn) | — | NOT STATED (25 Nov 2026, hub task 317; TB1) |
| `obligation_lb_Derakhshandeh2016Universal_universal_0` | — (withdrawn) | — | NOT STATED (25 Nov 2026, hub task 317; TB1) |
| `obligation_optimal_time_universal` | — (withdrawn) | — | NOT STATED (25 Nov 2026, hub task 317; TB1) |
| `obligation_optimal_moves_silbot_chirality` | `QuestionT` | every admitted team (`Bound.finite`) | PROVED (`RowsSilbotChirality.obligation_optimal_moves_silbot_chirality_proved`) — exact bound statement; caveat: the impossibility; no bound on moves or rounds is claimed — hub task 6101, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked after the binding recheck). Earlier: STATED ONLY |
| `obligation_optimal_time_silbot_chirality` | `QuestionT` | every admitted team (`Bound.finite`) | PROVED (`RowsSilbotChirality.obligation_optimal_time_silbot_chirality_proved`) — exact bound statement; caveat: the impossibility; no bound on moves or rounds is claimed — hub task 6101, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked after the binding recheck). Earlier: STATED ONLY |
| `open_silbot_chirality_shape_formation_amoebots_0` | `True` | — | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True) |
| `obligation_Navarra2023Line_silbot_line_0` | `ClaimT` | every admitted team (`Bound.finite`) | PROVED (`SilbotLineWRain.obligation_Navarra2023Line_silbot_line_0_proved`) — hub task 951, accepted 2 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (hub task 145 2b, 29 Nov 2026: stated over the SILBOT model `Silbot.model _ Silbot.lineReading`, with the 2-hop view and the SILBOT body, so L2 and L3 are resolved; the moves are `Silbot.work`, expansions plus contractions; earlier NOT STATED by the hub task 316 2b of 25 Nov 2026) |
| `obligation_Navarra2025Scattering_silbot_line_1` | `ClaimT` | every admitted team (`Bound.finite`) | PROVED (`SilbotLineWRain.obligation_Navarra2025Scattering_silbot_line_1_proved`) — hub task 951, accepted 2 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (hub task 145 2b, 29 Nov 2026: as row 10, over the SILBOT model; the survey's "immovable obstacles" belong to scattering, not line formation; earlier NOT STATED by the hub task 316 2b of 25 Nov 2026) |
| `obligation_lb_Derakhshandeh2015Leader_silbot_line_0` | `NeedsOmegaTimeT` | every admitted team (`Bound.finite`) | PROVED (`LineWorkLower.obligation_lb_Derakhshandeh2015Leader_silbot_line_0`, over the SILBOT model of the hub task 145 2b, 29 Nov 2026: the Lemma 7 argument on SILBOT steps, `LineWorkLower.SilbotRow.axis_work_lower`, constant 32, block start; non-vacuity `LineWorkLower.stay_meets_line`) — earlier: `LineWorkLower.lb_axis` over the old engine (hub task 316, 25 Nov 2026: over the variant's own goal `ExecGoalAxisLine`, a contracted line on any axis, Navarra2023Line Def. 2) — earlier: hub task 138, accepted 18 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'), over the family goal `GoalLine` |
| `obligation_optimal_moves_silbot_line` | `ThetaBoundTimeT` | every admitted team (`Bound.finite`) | NOT STATED (kept gated by the hub task 145 2b, 29 Nov 2026: the model is the SILBOT engine's, but its moves `Silbot.work` count expansions and contractions while the source counts movements, and `work ≤ 2·movements + n` is not proved (`Silbot.movements_le_work` gives only the lower direction); the lower half is row 12, proved; reason in `scripts/formalize.py` RESULT_NOT_STATED; earlier hub task 316: L2, L3) |
| `open_silbot_line_shape_formation_amoebots_0` | `True` | — | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True) |
| `open_silbot_line_shape_formation_amoebots_1` | `True` | — | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True) |

## Implementation audit — 6 November 2026

Examined, still **STATED ONLY**: `obligation_Derakhshandeh2016Universal_universal_0`, `obligation_DiLuna2020Shape_deterministic_0`, `obligation_DiLuna2020Shape_deterministic_0_moves`, `obligation_Navarra2023Line_silbot_line_0`, `obligation_Navarra2025Scattering_silbot_line_1`, `obligation_lb_Derakhshandeh2015Leader_silbot_line_0`, `obligation_lb_Derakhshandeh2016Universal_universal_0`, `obligation_lb_DiLuna2020Shape_deterministic_0`, `obligation_optimal_moves_deterministic`, `obligation_optimal_moves_silbot_line`, `obligation_optimal_time_universal`.

Admission imposes no target-size or target-shape condition, and these models use stationary movement. Arbitrary targets therefore obstruct the formation claims for model reasons; the lower and tight bounds additionally need an actual uniform solver and measured executions. The chirality questions must not be booked from such an obstruction.

These are model/verification findings, not new refutations or proved survey results. Existing historical sections describing models as missing predate `Models.lean`; generated models now exist. No new theorem is claimed in this audit.

## Model repair — 6 November 2026

Admission now requires a finite connected target of n nodes, and the particle engine permits expansion and contraction. Further source-specific target and initial conditions remain to be checked; no result is newly booked. See `proof/amoebot-statement-fixes-2026-11-06.md` for statement changes requested from the generator lane.

## Audit #316 (23-25 Nov 2026, coordinator 2b 25 Nov)

deterministic and silbot-line, against [DiLuna2020Shape], [Navarra2023Line], [Navarra2025Scattering]
and [Derakhshandeh2015Leader] (contract revision 1, approved with conditions 25 Nov; independent
review `indep-316.md`, ACCEPT WITH FOLLOW-UPS). Generator 2b: six rows NOT STATED
(`RESULT_NOT_STATED`): deterministic result 0 (time and moves rows) and its moves optimality (E1: the
matter engine passes no message, while [DiLuna2020Shape] p.7 and sect. 3.1 use them; D2: the family
goal is a translate of the target, the paper's shapes are equivalent up to rotation, reflection and
isotropic scaling, expanded particles allowed at the end); silbot-line results 0 and 1 and its moves
optimality (L2: the engine's view is one hop, the source's two, and 1 hop is open; L3: the SILBOT body).
silbot-line now has its own goal (`matter_assumption_files.json` `goals.shape-formation-amoebots.variants`,
`Assemble/Matter/Assumptions/Goal/ShapeFormationAmoebots/SilbotLine.lean`: `ExecGoalAxisLine`, a
contracted line on any of the three axes that stays, Navarra2023Line Def. 2, from a contracted start);
the lower bound (row 12) is PROVED over it (`LineWorkLower.lb_axis`, the alias keeps the row's name).
The deterministic goal D2 (`GoalEquiv` via `MinimalTarget`/`BaseShape`, Goal.lean) is defined but not
yet in the model; row 3 is restated on the contracted block start with an edge target (`compactEdge`,
CONDITIONAL on E1), not booked, and waits on that generator step. compare_models: `model_silbot_line`
has no `model_<v>_eq_assemble` by design; `parts_silbot_line_eq` (`with goal := ...SilbotLine.meaning`)
replaces it (compare_models.py accepts it since this 2b).
