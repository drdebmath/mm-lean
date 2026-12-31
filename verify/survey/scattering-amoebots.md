# Scattering of particles: the status of the family's obligations

The survey's family `scattering-amoebots` (model *programmable-matter*) has **1
variant** (`silbot`, the **standard** one) and **1 obligation**, recorded in
`MobilityMatters.Formalization.Claims.scattering_amoebots` (generated from
`../MobilityMatters/data/problems/scattering-amoebots.json` by
`scripts/formalize.py`), plus **2 optimality records** that the survey marks
*unknown* and that the generator therefore keeps as text.

The **goal** of the family, once, and its two measures (`time`, `moves`), are
formalised in `MobilityMatters/Survey/ScatteringAmoebots/Goal.lean`:

| goal | the survey's words | the Lean definition | the variants that use it |
|---|---|---|---|
| scattering of particles | "From any initial **configuration** of `n` **contracted** particles ..., the particles must reach a configuration in which no two occupy neighbouring nodes (a **scattered** configuration), and stop" | `MobilityMatters.Survey.ScatteringAmoebots.Scatters` (the spec predicate `MobilityMatters.Specs.ScattersParticles`, tagged `-- problem: scattering-amoebots`) | `silbot` |

The measures: `Survey.ScatteringAmoebots.ScatteringTime` (the round at which the
particles first stand in a scattered configuration, the time of first success of
`MobilityMatters.Common.Goals`) and `Survey.ScatteringAmoebots.Moves` (the number
of expansions and contractions -- the **work** -- the particles do; the survey's
`moves` measure is "total expansions and contractions (work)").  The survey's
`time` measure is "asynchronous rounds"; the relation between an asynchronous round
and the rounds of the Look–Compute–Move engine is **PENDING**
(`MobilityMatters/Matter/LCM.lean`).

The docstring of `Goal.lean` has the table that says, for the variant, which Lean
component realises each of its assumptions, and which components are still
**PENDING**.

## Status

| status | meaning |
|---|---|
| **PENDING model** | the obligation cannot be stated over a concrete model yet, because the model of its variant does not exist: the family has no model at all (the `Silbot.lean` file of `MobilityMatters/Survey/ScatteringAmoebots/` is missing, and the assembler of programmable matter, `MobilityMatters/Assemble/Matter.lean`, does not exist). |

**Every row below is PENDING model**: no variant of the family has a model yet, so no
obligation can be discharged here.  (This file never writes *STATED ONLY*: the
obligation of this family is not merely stated, it is not yet stateable.)

**The next step for this row** is: write
`MobilityMatters/Survey/ScatteringAmoebots/Silbot.lean`, with
`model_silbot : Formalization.Model` assembled from the components of the variant's
axis values (the table in the docstring of `Goal.lean` says which ones), and then
state the obligation there as `stmt_…`, or prove it.

## The obligations

| # | variant | obligation | kind | paper | the bounds of the survey | goal (Lean) | status | note |
|---|---|---|---|---|---|---|---|---|
| 1 | `silbot` | `obligation_Navarra2025Scattering_silbot_0` | `Claim` | [Navarra2025Scattering] | time: finite; the other measures are not constrained | `Scatters` | NOT GENERATED — no obligation `obligation_Navarra2025Scattering_silbot_0` exists (the claims file `Claims/ScatteringAmoebots/Silbot.lean` has only the `lb_` row; audit 15 Nov 2026, 2.3.7); was "PENDING model" | the model of the variant does not exist.  The generator reads the survey's *finite* as `Bound.finite`, that is, as *no* constraint on the time measure.  The **preconditions** of the result are *event-driven activation* ("a particle activates as soon as it admits a neighboring particle", [Navarra2023Line]) and the *1-hop view*; the first is **stronger** than the `weak` scheduler of the variant, so the survey itself notes that "the placement overstates the result" |

### Rows of the `Question` audit (24 October)

The survey's version 2026-10-22 records, for the variant `silbot`, the impossibility of
Theorem 4 of [Navarra2025Scattering] (a lower bound, and the optimality of the time, now
*impossible*); the rest of this file predates that version (the model `model_silbot` now
exists, in `MobilityMatters/Survey/ScatteringAmoebots/Models.lean`, and the result row 1
belongs to the new variant `event-driven`).  Both rows are generated on the class of the
instances of **three** particles (`QuestionOn`, from the table `QUESTION_ON` of
`scripts/formalize.py`): the survey's witness is "three particles in a row", and the plain
`Question` was false in every model of the variant, since one particle is always scattered.

| # | variant | obligation | kind | paper | the bounds of the survey | goal (Lean) | status | note |
|---|---|---|---|---|---|---|---|---|
| 2 | `silbot` | `obligation_lb_Navarra2025Scattering_silbot_0` | `QuestionOn` (team `= 3`) | [Navarra2025Scattering] | time: impossible (Theorem 4: deterministic, 1-hop view, no common direction and no chirality) | `Scatters` | REFUTED IN THE MODEL — 9 Dec 2026 (hub task 3147 tree, Lean d38aba3e9): `RowsSilbotRemaining.uniformCandidate_solves`, the uniform non-reversing candidate f=(4,4,0,0,2,2) scatters every admitted 3-particle start of `model_silbot`; a model-fidelity finding against [Navarra2025Scattering] Thm 4 p.5 (the model fixes per-particle frames), not a result about the source; the negation of the generated row as one declaration is a follow-up. Before: STATED ONLY | statement corrected 24 Oct (it was the plain `Question`, false through the one-particle solver); no theorem proves it.  What the model must still carry: (i) the **1-hop view** -- the survey says the question is "open with the 2-hop view of SILBOT", and `amoebaModel` has no view-radius axis; (ii) an adversarial schedule -- the goal of `amoebaModel` (`MatterGoal.holds`) is existential over executions; (iii) the axes `connectivity = connected` and `movement = stationary` of `axes_silbot` (assembler defaults, not recorded by the survey) make a scattered configuration of two or more particles unreachable, and `admits` does not require the shape condition that the goal checks; so in `model_silbot` the corrected row **holds by an artefact** (no three-particle algorithm can meet the goal at all), and a proof there would not be a result -- the witness `QuestionOn.Met` cannot be given in that model |
| 3 | `silbot` | `obligation_optimal_time_silbot` | `QuestionOn` (team `= 3`) | [Navarra2025Scattering] | time: impossible ("Impossible with a 1-hop view (Theorem 4); open with the 2-hop view of SILBOT") | `Scatters` | REFUTED IN THE MODEL — 9 Dec 2026, as row 2 (hub task 3147) | as row 2 (same statement, same theorem) |

The two **optimality** records of the survey's earlier version were recorded in
`Claims.scattering_amoebots` as comments only, because the model cannot state
them (that version recorded both measures as *unknown*; the time is now row 3):

| bound | variant | paper | why there is no proposition |
|---|---|---|---|
| time: unknown | `silbot` | [Navarra2025Scattering] | the survey does not record the measure as tight (unknown), so there is nothing to state |
| moves: unknown | `silbot` | [Navarra2025Scattering] | the survey does not record the measure as tight (unknown), so there is nothing to state |

## What is missing, in one place

* the **variant model**: `MobilityMatters/Survey/ScatteringAmoebots/Silbot.lean`,
  with `model_silbot : Formalization.Model`; nothing of the family is stated over
  a model yet;
* the **assembler of programmable matter**, from which the model of the variant is
  built: PENDING, `MobilityMatters/Assemble/Matter.lean`;
* the **asynchronous round** -- the survey's unit of time for this model, "an
  interval of time in which every particle is activated at least once"
  ([DAngelo2020Silent], §I) -- and its relation to the rounds of the
  Look–Compute–Move engine: PENDING, `MobilityMatters/Matter/LCM.lean`;
* the **event-driven activation** scheduler, which the survey's result assumes
  and which is stronger than the `weak` scheduler of the variant: PENDING,
  `MobilityMatters/Matter/Amoebots.lean`.  It is a **precondition** of the
  obligation, not a value of the axis.

The measures that are in place: the round-based time measure `ScatteringTime`
(`Goal.lean`, built on `FirstTime` of `Common/Goals.lean`) and the work measure
`Moves` (`Goal.lean`).

## What is proved

Only the *goal* and its *measures*, in
`MobilityMatters/Survey/ScatteringAmoebots/Goal.lean`:

* the goal of the family **is** the spec predicate `Specs.ScattersParticles`
  (`scatters_iff_specs`), and it holds exactly when the particles are scattered at
  some round and stop there (`scatters_iff`);
* the two halves of the goal: the particles **are scattered** at some round
  (`scatters_scattered`) and they **stop** (`scatters_stable`); the goal is an
  "eventually forever" goal in the vocabulary of `MobilityMatters.Common.Goals`
  (`scatters_eventuallyForever`) and the run is eventually constant
  (`scatters_eventuallyConstant`);
* the goal on an execution of the Look–Compute–Move engine of the amoebot model:
  `ExecutionConfig` and `ExecGoal`; and the fact that a scattered configuration
  contains no expanded particle, so the particles must be contracted when they stop
  (`not_scattered_of_expanded`);
* the **time measure** `ScatteringTime` is the time of first success of
  `Common/Goals.lean`, with `scatteringTime_spec`, `scatteringTime_le` and
  `scatteringTime_eq_zero`; the **moves measure** is the work of the particles
  (`actionWork`, `roundMoves`, `Moves`, `ScatteringMoves`), and it is not vacuous:
  the idle execution does `0` moves (`Moves_of_idle`);
* the **inclusions** between the values of the axes the family uses: the weak
  scheduler is the weakest value of the axis, so an execution under the strong
  scheduler -- and hence under the sequential one -- is an execution under it
  (`weakScheduler_of_strong`, `weakScheduler_of_sequential`);
* the **defaults** of the family: the assumptions the survey records for the
  variant `silbot` (`surveyAssumptions`, checked against the generated file by
  `surveyAssumptions_agree`), the level-0 values of the axes the variant does not
  record (`matterDefaults`, `defaultsFor`), the **standard values** of the family
  (`standardAssumptions`, checked by `standardAssumptions_agree`), and the fact
  that every axis of the model has a value in them
  (`standardAssumptions_has_every_axis`);
* the **sanity lemmas**: the goal of the family is satisfiable on a trivial
  instance -- the two particles at the nodes `(0,0)` and `(3,0)`, which are not
  neighbouring nodes, standing still (`farRun_scatters`, `farRun_goal`) -- and it
  is not met by every run: the two particles at the neighbouring nodes `(0,0)` and
  `(1,0)`, standing still, are never scattered (`nearRun_not_scatters`,
  `scatters_not_trivial`, `nearRun_goal_fails`).

No result of the survey is proved for this family yet.

[Navarra2023Line]: https://arxiv.org/abs/2307.16731
[Navarra2025Scattering]: https://doi.org/10.1016/j.jpdc.2025.105129
[DAngelo2020Silent]: https://doi.org/10.1109/ACCESS.2020.3038174

## Rows added 6 Nov 2026

| Obligation | Variant | Statement in words | Status |
|---|---|---|---|
| `obligation_Navarra2025Scattering_event_driven_0` | `event-driven` | The survey records scattering amoebots [Navarra2025Scattering] with finite time. | STATED ONLY — FALSE AT MODEL (`EventDrivenAlternating.ea_row_false`, hub task 7996, accepted 958426d2c, 30 Dec 2026): every program fails on some contracted start of at most 18 particles (`ea_no_solver`), so at this model the existence claim of Corollary 2 (p. 7) fails too, not only the proof of Theorem 6. Limits: the starts used are not connected (the source, section 4.1.2, allows any placement of contracted particles; the case of connected starts only is open for general programs); the scheduler is the reading `Silbot.EDAtOnce` of ED-Async (coordinator ruling, 30 Dec 2026), with frames, delays and the order of the moves chosen by the adversary; no common orientation or chirality. Earlier: open (hub #6100, 30 Dec 2026). The source's own Algorithm A fails over the model from five contracted particles in a line, connected (`RowsEventDriven.algorithmA_fails`); this contradicts the proof of Theorem 6, not the existence statement. No program that is rotation-equivariant on the views with one neighbour works (`no_rot_equivariant_solver`, starts not always connected). |
| `open_event_driven_scattering_amoebots_0` | `event-driven` | Bound the rounds and moves of scattering under event-driven activation [Navarra2025Scattering]. | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |
| `open_event_driven_scattering_amoebots_1` | `event-driven` | Scattering with obstacles: unsolvable deterministically with a 1-hop view even under a synchronous scheduler (Theorem 7 of [Navarra2025Scattering]); which extra capability (chirality, a 2-hop view, randomised choices) makes it solvable? | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |
| `open_silbot_scattering_amoebots_0` | `silbot` | Is scattering solvable in SILBOT with its original 2-hop view under adversarial activation? [Navarra2025Scattering] leave it open. | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |

## Generator switch — 6 Nov 2026: the team comes from the instance

The models are now `Assemble.MatterTeam.assembleT` (`scripts/generate_models.py`, `MATTER_TEAM_FAMILIES`): an algorithm is one rule for every positive team, and the instance supplies the team (`model_<variant>_teamAt`); the number of particles is the team. The generated obligations are `ClaimT`, `NeedsOmegaTimeT`, `ThetaBoundTimeT`, `QuestionT` and `QuestionOnT` (`scripts/formalize.py`, `amoebot_team_shape`). The sources of the family ([Navarra2025Scattering]) are stated for every connected configuration of `n` particles, so the team class of every row is every admitted team (`Bound.finite`); the impossibility of [Navarra2025Scattering] Theorem 4 (three particles in a row) takes the exact team three of the source (`Bound.exact 3`, in the agent slot). No row of the family was booked before the switch, so no proof is rebound and no row changes status; the lower bounds stay unproved (a lower bound needs a uniform solver in the same model, and none exists for this family yet). The table below is the current status of every generated row; it supersedes the `PENDING model` cells above (the generated models of every variant exist, `Models.lean`).

| obligation | generated shape | team class | status |
|---|---|---|---|
| `obligation_lb_Navarra2025Scattering_silbot_0` | `QuestionOnT` | exact team `3` | REFUTED IN THE MODEL — 9 Dec 2026 (hub task 3147, `uniformCandidate_solves`; fidelity finding vs Thm 4 p.5) |
| `obligation_optimal_time_silbot` | `QuestionOnT` | exact team `3` | REFUTED IN THE MODEL — 9 Dec 2026 (hub task 3147, `uniformCandidate_solves`; fidelity finding vs Thm 4 p.5) |
| `open_silbot_scattering_amoebots_0` | `True` | — | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True) |
| `obligation_Navarra2025Scattering_event_driven_0` | `ClaimT` | every admitted team (`Bound.finite`) | STATED ONLY — FALSE AT MODEL (`EventDrivenAlternating.ea_row_false`, hub task 7996) |
| `open_event_driven_scattering_amoebots_0` | `True` | — | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True) |
| `open_event_driven_scattering_amoebots_1` | `True` | — | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True) |

## Implementation audit — 6 November 2026

Examined, still **STATED ONLY**: `obligation_Navarra2025Scattering_event_driven_0` (false at the model, see its row), `obligation_lb_Navarra2025Scattering_silbot_0`, `obligation_optimal_time_silbot`.

Both variants use stationary movement; the three-particle questions require a nonvacuity witness in that same model, and the event-driven claim needs a uniform solver. The earlier description of Solves as existential is stale: it now requires all admissible runs. View radius and physically appropriate movement remain model issues.

These are model/verification findings, not new refutations or proved survey results. Existing historical sections describing models as missing predate `Models.lean`; generated models now exist. No new theorem is claimed in this audit.

## Model repair — 6 November 2026

The particle engine permits expansion and contraction. The source-specific view and movement mechanism remain to be checked; no result is newly booked. See `proof/amoebot-statement-fixes-2026-11-06.md` for statement changes requested from the generator lane.

## Model repair — hub task 147 (25 Nov 2026)

Models repaired by hub task 147 (25 Nov 2026): connectivity `free` (`Assemble/Matter/Assumptions/Model/Connectivity/Free.lean`), shape `any` (`Assemble/Matter/Assumptions/Model/Shape/Any.lean`), family input `ContractedInit` (`Assemble/Matter/Assumptions/Goal/ScatteringAmoebots.lean`); D1-D3 of audit 134 fixed ([Navarra2025Scattering] Def. 2 and §4.1.2 allow disconnected starts; Def. 4 has no connectivity condition). Sanity (`Survey/ScatteringAmoebots/Sanity.lean`, PROVED): an admitted two-particle contracted start on which the goal is met (`far_goal`, `far_solves`) and an admitted adjacent start on which the stationary program fails (`near_goal_fails`). Rows `obligation_Navarra2025Scattering_event_driven_0`, `obligation_lb_Navarra2025Scattering_silbot_0`, `obligation_optimal_time_silbot` stay STATED ONLY over the repaired models. Open (follow-up D8): admitted weak and event-driven runs keep the particles on distinct nodes.

SILBOT engine (hub task 145 2b, 29 Nov 2026): both models are routed to `Assemble.Matter.Silbot.model`, `silbot` with `Silbot.scatteringReading` (one-hop view, fair adversarial activation) and `event-driven` with `Silbot.eventDrivenReading` ("as soon as" activation `Silbot.EDAtOnce`, time on the epochs `Silbot.EDAtOnceEpoch`, rulings of 29 and 30 Dec 2026, hub task 7790; only the time-finite component; the earlier "later" reading `Silbot.EventDriven` is `Silbot.eventDrivenLaterReading` and no row is bound to it); the goal is the family goal by `Silbot.scatter_bridge`. The sanity facts are re-proved over the routed model (`Survey/ScatteringAmoebots/Sanity.lean`), and admitted SILBOT runs keep particles on distinct nodes (`Silbot.Run.valid`, D8). Rows `obligation_Navarra2025Scattering_event_driven_0`, `obligation_lb_Navarra2025Scattering_silbot_0`, `obligation_optimal_time_silbot` stay STATED ONLY.

## SILBOT model fidelity — hub task 948 (27 Nov 2026)

Both SILBOT rows remain **STATED ONLY**. They pose the three-particle question over
`model_silbot`. That model permits an expanded particle to revoke its expansion
by returning to its tail (`contractTail` in `Matter/LCM.lean`, D4). The weak
scheduler checks round-based executions for compatibility with fair ASYNC
traces. The rows quantify over those round executions, which do not expose
individual stale-view steps (D5). Theorem 4 of [Navarra2025Scattering] uses
committed expansion. Its adversary fails for A**-type programs that can revoke
the middle particle’s expansion, so the theorem does not establish either row
in this model. Engine task #145 tracks committed expansion and stale views for
the SILBOT proof in #948.
