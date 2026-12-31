# Coating: the status of the family's obligations

The survey's family `coating-amoebots` (**programmable matter**) has **2 variants** and
**9 obligations**, all of them recorded in
`MobilityMatters.Formalization.Claims.coating_amoebots` (generated from
`../MobilityMatters/data/problems/coating-amoebots.json` by `scripts/formalize.py`),
plus **2 open questions**.

The **goals** of the family, once -- one per variant -- and its two measures (`time`,
`moves`), are formalised in `MobilityMatters/Survey/CoatingAmoebots/Goal.lean`:

| goal variant | the survey's words | the Lean definition | the variants that use it |
|---|---|---|---|
| universal coating | "Any object admitting a uniform coating is coated with optimal work, and in $\Theta(n)$ rounds with high probability" | `MobilityMatters.Survey.CoatingAmoebots.GoalUniversal` (the spec predicate `MobilityMatters.Specs.Coats`, tagged `-- problem: coating-amoebots`) | `universal` |
| single-layer coating with compaction of holes | "Single-layer coating of a **convex** object, together with compaction of holes" | `MobilityMatters.Survey.CoatingAmoebots.GoalSilbot` (= `CoatsSingleLayer` ∧ `Compacted`) | `silbot` |

The measures: `CoatingTime` (the first round at which the object is coated; the survey's
`time` measure, in **asynchronous rounds**, read through the time of first success of
`MobilityMatters.Common.Goals`) and `Moves` (the **work**, the number of expansions and
contractions, counted on an execution of the Look–Compute–Move engine of the amoebot
model).

The docstring of `Goal.lean` has the table that says, for each of the 2 variants, which
Lean component realises each of its assumptions, and which components are still
**PENDING**.

## Status

| status | meaning |
|---|---|
| **PENDING model** | the obligation cannot be stated over a concrete model yet, because the model of its variant does not exist: the family has no model of its own (the `<Variant>.lean` files of `MobilityMatters/Survey/CoatingAmoebots/` are missing; the assembler of the matter model, `MobilityMatters/Assemble/Matter.lean`, exists and reads the goal of the family as `Specs.Coats`, but the models of the two variants have to be written). |

**Every row below is PENDING model**: no variant of the family has a model yet, so no
obligation can be discharged here.  (This file never writes *STATED ONLY*: the
obligations of this family are not merely stated, they are not yet stateable.)

**The next step for every row** is the same: write
`MobilityMatters/Survey/CoatingAmoebots/<variant>.lean`, with
`model_<variant> : Formalization.Model` assembled from the components of the variant's
axis values (the table in the docstring of `Goal.lean` says which ones), and then
state the obligation there as `stmt_…`, or prove it.

## The obligations

| # | variant | obligation | kind | paper | the bounds of the survey | goal (Lean) | status | note |
|---|---|---|---|---|---|---|---|---|
| 1 | `universal` | `obligation_Derakhshandeh2017Coating_universal_0` | `Claim` | [Derakhshandeh2017Coating] | moves: O(n²) | `GoalUniversal` | NOT STATED (hub task 132, `RESULT_NOT_STATED`) | the model of the variant does not exist; the survey's `moves` measure is read by the model as its **time** measure **23 Nov 2026 (hub task 132, audit; Lean 2b commit of this run):** NOT STATED (`RESULT_NOT_STATED`): the engine cannot state it (object invisible and penetrable, engine finding E7; no neighbour memory E1; orientations re-chosen E2). Over the generated model the upper row was false (empty object admitted) (scratch `T132.*`, ownscratch/t132/Refute.lean, not in the library). Restate after engine task 144 with `ValidUniversal` / `GoalUniversalStable` (Goal.lean, hub task 132). |
| 2 | `universal` | `obligation_Daymude2018Coating_universal_1` | `Claim` | [Daymude2018Coating] | time: O(n) (with high probability) | `GoalUniversal` | NOT STATED (hub task 132, `RESULT_NOT_STATED`) | the model of the variant does not exist; the **randomised engine** -- "with high probability" -- is PENDING (`MobilityMatters/Common/Round.lean`) **23 Nov 2026 (hub task 132, audit; Lean 2b commit of this run):** NOT STATED (`RESULT_NOT_STATED`): the engine cannot state it (object invisible and penetrable, engine finding E7; no neighbour memory E1; orientations re-chosen E2; w.h.p. bound, no randomised engine). Over the generated model the upper row was false (empty object admitted) (scratch `T132.*`, ownscratch/t132/Refute.lean, not in the library). Restate after engine task 144 with `ValidUniversal` / `GoalUniversalStable` (Goal.lean, hub task 132). |
| 3 | `universal` | `obligation_lb_Daymude2018Coating_universal_0` | lower bound | [Daymude2018Coating] | time: at least Ω(n) | `GoalUniversal` | NOT STATED (hub task 132, `RESULT_NOT_STATED`) | the model of the variant does not exist; the preconditions ("Lemma 1: deterministic worst case"; "a line of $n$ particles attached to the object by one particle, the object's boundary longer than $n$") are **not** axis values of the variant, so they are preconditions of the obligation **23 Nov 2026 (hub task 132, audit; Lean 2b commit of this run):** NOT STATED (`RESULT_NOT_STATED`): the engine cannot state it (object invisible and penetrable, engine finding E7; no neighbour memory E1; orientations re-chosen E2). Over the generated model the lower bound was vacuous (scratch `T132.*`, ownscratch/t132/Refute.lean, not in the library). Restate after engine task 144 with `ValidUniversal` / `GoalUniversalStable` (Goal.lean, hub task 132). |
| 4 | `universal` | `obligation_lb_Derakhshandeh2017Coating_universal_1` | lower bound | [Derakhshandeh2017Coating] | moves: at least Ω(n²) | `GoalUniversal` | NOT STATED (hub task 132, `RESULT_NOT_STATED`) | the model of the variant does not exist; the precondition ("Lemma 15") is not an axis value, so it is a precondition of the obligation **23 Nov 2026 (hub task 132, audit; Lean 2b commit of this run):** NOT STATED (`RESULT_NOT_STATED`): the engine cannot state it (object invisible and penetrable, engine finding E7; no neighbour memory E1; orientations re-chosen E2). Over the generated model the lower bound was vacuous (scratch `T132.*`, ownscratch/t132/Refute.lean, not in the library). Restate after engine task 144 with `ValidUniversal` / `GoalUniversalStable` (Goal.lean, hub task 132). |
| 5 | `universal` | `obligation_optimal_moves_universal` | tightness (`ThetaBound`) | — | moves: tight, Θ(n²) | `GoalUniversal` | NOT STATED (hub task 132, `RESULT_NOT_STATED`) | the model of the variant does not exist; the tightness is the claim of row 1 together with the Ω-shape of row 4 **23 Nov 2026 (hub task 132, audit; Lean 2b commit of this run):** NOT STATED (`RESULT_NOT_STATED`): the engine cannot state it (object invisible and penetrable, engine finding E7; no neighbour memory E1; orientations re-chosen E2). Over the generated model the row was false (its upper half) (scratch `T132.*`, ownscratch/t132/Refute.lean, not in the library). Restate after engine task 144 with `ValidUniversal` / `GoalUniversalStable` (Goal.lean, hub task 132). |
| 6 | `universal` | `obligation_optimal_time_universal` | tightness (`ThetaBound`) | — | time: tight, Θ(n) | `GoalUniversal` | NOT STATED (hub task 132, `RESULT_NOT_STATED`) | the model of the variant does not exist; the tightness is the claim of row 2 together with the Ω-shape of row 3 **23 Nov 2026 (hub task 132, audit; Lean 2b commit of this run):** NOT STATED (`RESULT_NOT_STATED`): the engine cannot state it (object invisible and penetrable, engine finding E7; no neighbour memory E1; orientations re-chosen E2). Over the generated model the row was false (its upper half) (scratch `T132.*`, ownscratch/t132/Refute.lean, not in the library). Restate after engine task 144 with `ValidUniversal` / `GoalUniversalStable` (Goal.lean, hub task 132). |
| 7 | `silbot` | `obligation_Navarra2023Coating_silbot_0` | `Claim` | [Navarra2023Coating] | time: O(n²) | `GoalSilbot` | NOT STATED (hub task 132, `RESULT_NOT_STATED`) | the model of the variant does not exist; the **two-hop view** and the **exterior awareness** of the SILBOT particles are PENDING (`MobilityMatters/Matter/LCM.lean`) **23 Nov 2026 (hub task 132, audit; Lean 2b commit of this run):** NOT STATED (`RESULT_NOT_STATED`): the engine cannot state it (object invisible and penetrable, engine finding E7; no neighbour memory E1; orientations re-chosen E2; 1-hop view without exterior awareness, SILBOT move semantics D11-D12). Over the generated model the upper row was false (empty object admitted) (scratch `T132.*`, ownscratch/t132/Refute.lean, not in the library). Restate after engine task 144 with `ValidSilbot` / `GoalSilbotStable` (Goal.lean, hub task 132). |
| 8 | `silbot` | `obligation_lb_Navarra2023Coating_silbot_0` | lower bound | [Navarra2023Coating] | time: at least Ω(n²) | `GoalSilbot` | NOT STATED (hub task 132, `RESULT_NOT_STATED`) | the model of the variant does not exist; the precondition ("informal argument before Theorem 4, not a theorem") is not an axis value, so it is a precondition of the obligation **23 Nov 2026 (hub task 132, audit; Lean 2b commit of this run):** NOT STATED (`RESULT_NOT_STATED`): the engine cannot state it (object invisible and penetrable, engine finding E7; no neighbour memory E1; orientations re-chosen E2; the source gives an informal argument only). Over the generated model the lower bound was vacuous (scratch `T132.*`, ownscratch/t132/Refute.lean, not in the library). Restate after engine task 144 with `ValidSilbot` / `GoalSilbotStable` (Goal.lean, hub task 132). |
| 9 | `silbot` | `obligation_optimal_time_silbot` | tightness (`ThetaBound`) | — | time: tight, Θ(n²) | `GoalSilbot` | NOT STATED (hub task 132, `RESULT_NOT_STATED`) | the model of the variant does not exist; the tightness is the claim of row 7 together with the Ω-shape of row 8 **23 Nov 2026 (hub task 132, audit; Lean 2b commit of this run):** NOT STATED (`RESULT_NOT_STATED`): the engine cannot state it (object invisible and penetrable, engine finding E7; no neighbour memory E1; orientations re-chosen E2; SILBOT view and move semantics D11-D12). Over the generated model the row was false (its upper half) (scratch `T132.*`, ownscratch/t132/Refute.lean, not in the library). Restate after engine task 144 with `ValidSilbot` / `GoalSilbotStable` (Goal.lean, hub task 132). |
| 10 | `silbot` | `open_silbot_coating_amoebots_0` | open question | [Navarra2023Coating] | — (text only) | `GoalSilbot` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True) | the model of the variant does not exist; the question names no measure the model can state, so the generated file records it as text **23 Nov 2026 (hub task 132):** the model now exists (`Models/Silbot.lean`); the open question stays a text-only placeholder, unchanged. |
| 11 | `silbot` | `open_silbot_coating_amoebots_1` | open question | [Navarra2023Coating] | — (text only) | `GoalSilbot` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True) | the model of the variant does not exist; the question names no measure the model can state, so the generated file records it as text **23 Nov 2026 (hub task 132):** the model now exists (`Models/Silbot.lean`); the open question stays a text-only placeholder, unchanged. |

SILBOT engine (hub task 145 2b, 29 Nov 2026): the model of `silbot` is routed to `Assemble.Matter.Silbot.model _ Silbot.coatingReading` (2-hop view with IN/OUT from Navarra2023Coating §2, SILBOT physics, goal `Specs.Coats` by `Silbot.coat_bridge`); declared deviations: no `obj` reading, object-bounded holes read OUT, semi-occupied nodes read empty, no object physics. Rows 7-9 stay NOT STATED (object physics missing, empty object admitted).

Rows 1–9 are the **9 obligations** of the family; rows 10 and 11 are the **open
questions** of the survey for the family.

## The bounds that the generator kept as text

One record of the survey is not a proposition in the generated file, and it is kept as
a comment there (the generator's audit is in `verify/survey/00-generator.md`):

| record | variant | paper | why there is no proposition |
|---|---|---|---|
| the optimality of the measure `moves` of the variant `silbot` | `silbot` | — | the survey records this optimality as **unknown** ("—"), so there is nothing to state |

Two further remarks about the reading of the bounds, both from the generator's audit:

* the model of the Framework has **one** time measure, and the survey has two
  time-like ones (`time` and `moves`); the generator maps `moves` to the model's
  `time`.  The two lower bounds of the variant `universal` (row 3, on `time`, and
  row 4, on `moves`) are therefore two claims about two *different* models: one whose
  time is the rounds, one whose time is the work.  The goal layer of this family keeps
  the two measures apart (`CoatingTime` and `Moves`), and the model layer has to
  choose which one it uses;
* the preconditions of rows 3, 4 and 8 ("Lemma 1", "Lemma 15", "an informal argument
  before Theorem 4") are **not** axis values of the variants, so they cannot be
  assumptions of the model; they are preconditions of the obligations, to be recorded
  when the obligations are stated.

## What is missing, in one place

* the **variant models**: `MobilityMatters/Survey/CoatingAmoebots/<variant>.lean`, one
  per variant, each with `model_<variant> : Formalization.Model`; nothing of the
  family is stated over a model yet;
* the **assembler of the matter model** exists -- `MobilityMatters/Assemble/Matter.lean`
  has `assemble : MatterAxes → MatterGoal → Formalization.Model`, and it reads the goal
  of this family as the specification `Specs.Coats` (`MatterTask .coating`); what is
  missing is the *model of each variant*, that is, the axes of the variant and its
  goal packaged for the assembler;
* the **randomised engine**: the coins of the particles and the probability semantics
  of the guarantee "with high probability" of [Daymude2018Coating]: PENDING,
  `MobilityMatters/Common/Round.lean`;
* the **two-hop view** and the **exterior awareness** of the SILBOT particles
  ([Navarra2023Coating], §2): PENDING, `MobilityMatters/Matter/LCM.lean`, whose view of
  a particle is the state of its six neighbours;
* the **convexity** of the object, which the variant `silbot` needs ("Given a convex
  object occupying some connected cells of the grid", [Navarra2023Coating], §1.1), and
  the **validity** conditions of the instances of [Derakhshandeh2017Coating] (§1.2: the
  object and the particle system are connected, the object does not contain any holes,
  and it cannot form a tunnel of width less than $2(\lceil B/n\rceil + 1)$): these are
  properties of the *instance*, and the model of the variant has to carry them;
* the **stability** of the coating: the papers define a legal configuration to be
  *stable* -- "no particle in `C` ever performs a state change or movement"
  ([Derakhshandeh2017Coating], §1.2) -- while the repository's specification
  `Specs.Coats` says only that at some round the layers are filled.  The goal of the
  family is the *shape* of the coating, and the stability of the particles afterwards
  is a property of the *algorithms*: the model layer has to record it, as a condition
  on the executions the obligations are about.

The measures that are in place: the round-based time measure `CoatingTime`
(`Goal.lean`, built on `FirstTime` of `Common/Goals.lean`) and the work measure
`Moves` (`Goal.lean`, counted on the executions of the amoebot system).

## What is proved

Only the *goal* and its *measures*, in `MobilityMatters/Survey/CoatingAmoebots/Goal.lean`:

* the goal of the variant `universal` **is** the spec predicate `Specs.Coats`
  (`goalUniversal_iff_specs`), read at one round (`coats_iff_exists_coatsAt`) and in
  the temporal vocabulary of `Common/Goals.lean` (`coats_eventually`);
* the goal of the variant `silbot` is the **single-layer** goal and the **compaction**
  of holes, and the single-layer goal **implies** the spec predicate
  (`coatsSingleLayer_imp_coats`, `goalSilbot_imp_coats`);
* the goals on an execution of the Look–Compute–Move engine of the amoebot model:
  `ExecGoal` and `ExecGoalSilbot`;
* the **time measure** `CoatingTime` is the time of first success of
  `Common/Goals.lean`, with `coatingTime_spec`, `coatingTime_le`,
  `coatingTime_eq_zero` and `coatingTime_le_of_coats`; the **work measure** `Moves`
  counts the shape changes of the particles, with `moves_zero`, `moves_mono`,
  `movesInRound_pos_of_moved` and `moves_pos_of_moved`;
* the **inclusions** between the values of the axes the family uses: the strong
  scheduler of the standard variant determines the weak scheduler of the variant
  `silbot` (`strong_is_weak_scheduler`), and the sequential scheduler of the classical
  amoebot model determines the strong one (`sequential_is_strong_scheduler`);
* the **defaults** of the family: the assumptions the survey records for the two
  variants (`surveyAssumptions`, checked against the generated file by
  `surveyAssumptions_agree`), the level-0 values of the axes a variant does not record
  (`defaults`, `defaultsFor`), the **standard values** (`standardAssumptions`,
  `standardAssumptions_eq`, `standardAssumptions_agrees`), the **default assumptions**
  (`defaultAssumptions`, `defaultAssumptions_contains`) and the **ignored axes**
  (`ignoredAxes`, empty);
* the **sanity lemmas**: each goal of the family is satisfiable on a trivial instance
  -- six particles on the six nodes that neighbour a one-node object, standing still
  (`goalUniversal_satisfiable`, `goalSilbot_satisfiable`) -- and neither of them is
  trivially true: the particles that stand on a node of the second layer never coat
  the object (`goalUniversal_not_trivial`, `goalSilbot_not_trivial`);
* the **geometry** of the trivial instance, which the compaction lemma needs: the six
  nodes of the first layer (`firstLayer`, `mem_firstLayer_iff`, `firstLayer_rows` and
  the three row lemmas), the rays of the lattice (`eastRay`, `westRay`, `rayWalk`),
  the fact that every node outside the first layer sees infinity
  (`exists_ray_free`, `not_isHoleNode_firstLayer`), and the **layers** around the
  one-node object (`inLayer_singleNode`, `dist_origin_firstLayer`, `dist_origin_two`).

No result of the survey is proved for this family yet.

[Derakhshandeh2017Coating]: https://doi.org/10.1016/j.tcs.2016.02.039
[Daymude2018Coating]: https://doi.org/10.1007/s11047-017-9658-6
[Navarra2023Coating]: https://doi.org/10.4230/LIPIcs.OPODIS.2023.25

## Rows added 6 Nov 2026

| Obligation | Variant | Statement in words | Status |
|---|---|---|---|
| `obligation_Daymude2018Coating_universal_1` | `universal` | The survey records coating amoebots [Daymude2018Coating] with $O(n)$ time. | STATED ONLY — no proof found for the generated obligation. |
| `obligation_Derakhshandeh2017Coating_universal_0` | `universal` | The survey records coating amoebots [Derakhshandeh2017Coating] with $O(n^2)$ moves. | STATED ONLY — no proof found for the generated obligation. |
| `obligation_Navarra2023Coating_silbot_0` | `silbot` | The survey records coating amoebots [Navarra2023Coating] with $O(n^2)$ time. | STATED ONLY — no proof found for the generated obligation. |
| `obligation_lb_Daymude2018Coating_universal_0` | `universal` | Survey lower bound [Daymude2018Coating] on the measure `time`: at least \Omega(n). | STATED ONLY — no proof found for the generated obligation. |
| `obligation_lb_Derakhshandeh2017Coating_universal_1` | `universal` | Survey lower bound [Derakhshandeh2017Coating] on the measure `moves`: at least \Omega(n^2). | STATED ONLY — no proof found for the generated obligation. |
| `obligation_lb_Navarra2023Coating_silbot_0` | `silbot` | Survey lower bound [Navarra2023Coating] on the measure `time`: at least \Omega(n^2). | STATED ONLY — no proof found for the generated obligation. |
| `obligation_optimal_moves_universal` | `universal` | the measure `moves` of the variant "Universal coating" is tight. $\Theta(n^2)$ moves. | STATED ONLY — no proof found for the generated obligation. |
| `obligation_optimal_time_silbot` | `silbot` | the measure `time` of the variant "SILBOT, chirality, deterministic" is tight. $\Theta(n^2)$ rounds; the lower bound is argued informally. | STATED ONLY — no proof found for the generated obligation. |
| `obligation_optimal_time_universal` | `universal` | the measure `time` of the variant "Universal coating" is tight. $\Theta(n)$ rounds. | STATED ONLY — no proof found for the generated obligation. |
| `open_silbot_coating_amoebots_0` | `silbot` | Coating in SILBOT without chirality [Navarra2023Coating]. | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |
| `open_silbot_coating_amoebots_1` | `silbot` | Multi-layer coating, which "seems unfeasible" in SILBOT [Navarra2023Coating]. | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |

## Generator switch — 6 Nov 2026: the team comes from the instance

The models are now `Assemble.MatterTeam.assembleT` (`scripts/generate_models.py`, `MATTER_TEAM_FAMILIES`): an algorithm is one rule for every positive team, and the instance supplies the team (`model_<variant>_teamAt`); the number of particles is the team. The generated obligations are `ClaimT`, `NeedsOmegaTimeT`, `ThetaBoundTimeT`, `QuestionT` and `QuestionOnT` (`scripts/formalize.py`, `amoebot_team_shape`). The sources of the family ([Derakhshandeh2017Coating], [Daymude2018Coating], [Navarra2023Coating]) are stated for every connected configuration of `n` particles, so the team class of every row is every admitted team (`Bound.finite`). No row of the family was booked before the switch, so no proof is rebound and no row changes status; the lower bounds stay unproved (a lower bound needs a uniform solver in the same model, and none exists for this family yet). The table below is the current status of every generated row; it supersedes the `PENDING model` cells above (the generated models of every variant exist, `Models.lean`).

| obligation | generated shape | team class | status |
|---|---|---|---|
| `obligation_Derakhshandeh2017Coating_universal_0` | `ClaimT` | every admitted team (`Bound.finite`) | STATED ONLY |
| `obligation_Daymude2018Coating_universal_1` | `ClaimT` | every admitted team (`Bound.finite`) | STATED ONLY |
| `obligation_lb_Daymude2018Coating_universal_0` | `NeedsOmegaTimeT` | every admitted team (`Bound.finite`) | STATED ONLY |
| `obligation_lb_Derakhshandeh2017Coating_universal_1` | `NeedsOmegaTimeT` | every admitted team (`Bound.finite`) | STATED ONLY |
| `obligation_optimal_moves_universal` | `ThetaBoundTimeT` | every admitted team (`Bound.finite`) | STATED ONLY |
| `obligation_optimal_time_universal` | `ThetaBoundTimeT` | every admitted team (`Bound.finite`) | STATED ONLY |
| `obligation_Navarra2023Coating_silbot_0` | `ClaimT` | every admitted team (`Bound.finite`) | STATED ONLY |
| `obligation_lb_Navarra2023Coating_silbot_0` | `NeedsOmegaTimeT` | every admitted team (`Bound.finite`) | STATED ONLY |
| `obligation_optimal_time_silbot` | `ThetaBoundTimeT` | every admitted team (`Bound.finite`) | STATED ONLY |
| `open_silbot_coating_amoebots_0` | `True` | — | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True) |
| `open_silbot_coating_amoebots_1` | `True` | — | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True) |

## Implementation audit — 6 November 2026

Examined, still **STATED ONLY**: `obligation_Daymude2018Coating_universal_1`, `obligation_Derakhshandeh2017Coating_universal_0`, `obligation_Navarra2023Coating_silbot_0`, `obligation_lb_Daymude2018Coating_universal_0`, `obligation_lb_Derakhshandeh2017Coating_universal_1`, `obligation_lb_Navarra2023Coating_silbot_0`, `obligation_optimal_moves_universal`, `obligation_optimal_time_silbot`, `obligation_optimal_time_universal`.

The object is unrestricted by admission and movement is stationary. The formation claims and nonvacuous lower/tight bounds require a suitable object domain, movement and a uniform solver; no such solver is established here.

These are model/verification findings, not new refutations or proved survey results. Existing historical sections describing models as missing predate `Models.lean`; generated models now exist. No new theorem is claimed in this audit.

## Model repair — 6 November 2026

The particle engine permits expansion and contraction. Object feasibility and the source-specific coating model remain open; no result is newly booked. See `proof/amoebot-statement-fixes-2026-11-06.md` for statement changes requested from the generator lane.

## Audit against the sources — 23 Nov 2026 (hub task 132)

Sources: [Derakhshandeh2017Coating], [Daymude2018Coating], [Navarra2023Coating]. Every result, lower-bound and optimality
row of `universal` and `silbot` is NOT STATED (`RESULT_NOT_STATED` of `scripts/formalize.py`): the Matter engine reads the
object only in the goal (particles neither see it nor are kept out of it, engine finding E7), a particle reads no
neighbour memory (E1), port labels are re-chosen every round (E2), and the family goal's input is `True`, so an empty,
infinite or particle-overlapping object is admitted (contract D1). SILBOT also needs the 2-hop view, exterior awareness
and its move semantics (D11, D12). Over the generated models the upper rows were false and the lower rows vacuous
(scratch refutations `T132.*`, `T190.object_blind`; not kept in the library). The paper inputs and goals are in
`Survey/CoatingAmoebots/Goal.lean`: `ValidUniversal`, `GoalUniversalStable`, `ValidSilbot` (convexity read as geodesic
convexity), `GoalSilbotStable`, with `coatsAt_legal`, `legal_coatsAt`, `goalUniversalStable_coats` and satisfiable /
not-trivial lemmas (PROVED). Readings beyond the papers: particle/object disjointness in `LegalAt` and `ValidSilbot`.
The model docstrings carry the assumptions (`MODEL_NOTES`). Restatement waits for engine task 144 (object-aware view and
blocking, neighbour memory, fixed orientations); the posted engine patch (per-variant input and goal, E6) is applied only
after it. Follow-ups noted at acceptance: the Goal.lean module docstring still says the models are PENDING and describes
the object as impenetrable; `ValidUniversal` admits zero particles; `GoalSilbot` (unused) has separate witnesses for
coating and compaction.
