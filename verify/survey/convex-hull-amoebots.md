# Convex hull formation: the status of the family's obligations

The survey's family `convex-hull-amoebots` (model `programmable-matter`) has
**1 variant** and **1 obligation**, both recorded in
`MobilityMatters.Formalization.Claims.convex_hull_amoebots` (generated from
`../MobilityMatters/data/problems/convex-hull-amoebots.json` by
`scripts/formalize.py`).

The **goal** of the family, once, and its two measures (`time`, `moves`), are
formalised in `MobilityMatters/Survey/ConvexHullAmoebots/Goal.lean`:

| goal variant | the survey's words | the Lean definition | the variants that use it |
|---|---|---|---|
| convex hull formation | "Particles must form the **convex hull** (and the weak $\mathcal{O}_\Delta$-hull) of a fixed **object**" | `MobilityMatters.Survey.ConvexHullAmoebots.FormsConvexHull` (the spec predicate `MobilityMatters.Specs.FormsConvexHull`, tagged `-- problem: convex-hull-amoebots`) | `basic` (**standard**) |

The measures: `Survey.ConvexHullAmoebots.HullTime` (the first round in which the
particles stand on the boundary of the hull *and keep standing there*) and
`Survey.ConvexHullAmoebots.movesOf` (the total **work** -- expansions and
contractions -- of the first `T` rounds of an execution of the amoebot model;
`actionWork` gives the work of a single action).

The docstring of `Goal.lean` has the table that says, for the variant, which
Lean component realises each of its assumptions, and which components are still
**PENDING**.

## Status

| status | meaning |
|---|---|
| **PENDING model** | the obligation cannot be discharged yet: the model of its variant does not exist.  The goal and the measures of the family are formalised in `Goal.lean`; what is missing is the model (`MobilityMatters/Survey/ConvexHullAmoebots/Basic.lean`), the assembler of the matter (`MobilityMatters/Assemble/Matter.lean`), the **asynchronous round** measure of the paper's time measure (`MobilityMatters/Matter/LCM.lean`), and a slot for the `moves` measure in `Formalization.Model` (`MobilityMatters/Formalization/Framework.lean`). |

**Every row below is PENDING model**: the family has no model at all, so no
obligation can be discharged here.  (This file never writes *STATED ONLY*: the
obligations of this family are not merely stated, they are not yet stateable.)

**The next step for every row** is the same: write
`MobilityMatters/Survey/ConvexHullAmoebots/Basic.lean`, with
`model_basic : Formalization.Model` assembled from the components of the
variant's axis values (the table in the docstring of `Goal.lean` says which
ones), and then state the obligation there as `stmt_…`, or prove it.

## The obligations

| # | variant | obligation | kind | paper | the bounds of the survey | goal (Lean) | status | note |
|---|---|---|---|---|---|---|---|---|
| 1 | `basic` | `obligation_Daymude2020Hull_basic_0` | `Claim` | [Daymude2020Hull] | time: `O(B)`; the generator could not read the bound off automatically, so the measure is left unconstrained in the proposition | `FormsConvexHull` | NOT STATED (hub task 190, 22 Nov 2026: `RESULT_NOT_STATED` of `scripts/formalize.py`; Thm 33 needs a visible, impenetrable object, neighbour read/write memory and an initial leader, and the matter engine has none; pending the engine task, hub task 144). Earlier: PENDING model | the model of the variant does not exist; `B`, the length of the object's boundary, is the parameter the bound is written in terms of, and the model has no slot for it; the **preconditions** of the paper are recorded below |

## The records that `Claims.lean` states as text only

The survey records two more things for this family that the generator could not
turn into a proposition.  They are listed here so that no record of the survey
is lost; the survey's own words are in `Claims.lean`.

| # | variant | record | kind | paper | what the survey records | status |
|---|---|---|---|---|---|---|
| 2 | `basic` | — (no proposition in `Claims.lean`) | optimality | — | the measure `moves` is **unknown** ("—") | PENDING model |
| 3 | `basic` | — (no proposition in `Claims.lean`) | optimality | — | the measure `time` is **unknown**; "No lower bound found." | PENDING model |

## The preconditions of the obligation

[Daymude2020Hull], §1.2, states the problem with three hypotheses that the
model of the family does not have a slot for.  They are **preconditions of the
obligation**, not parts of the model (`DESIGN.md` asks for it this way):

| precondition | what the paper says | where the model would have to carry it |
|---|---|---|
| the **leader** | "P contains a unique leader particle `ℓ` initially adjacent to O" | a distinguished particle at the start of the run; the model of the family has no slot for it |
| the **number of particles** | "there are at least \|P\| > log₂(\|H(O)\|) particles in the system" | the counters of the algorithm are distributed over the particles, so the bound needs the size of the team; the model's `agents` field could carry it |
| the **tunnels** | "O does not have any tunnels of width 1" | a property of the object; the model's `World` would have to carry it |

## The components of the variant

| assumption value | the Lean component | file |
|---|---|---|
| memory = constant | `Matter.ConstantMemoryRule` | `Matter/Amoebots.lean` |
| scheduler = strong | `Matter.StrongScheduler` | `Matter/Amoebots.lean` |
| orientation = none (the default) | `Matter.NoOrientation` | `Matter/Amoebots.lean` |
| algorithm = deterministic (the default) | `Matter.DeterministicRule` | `Matter/Amoebots.lean` |
| shape = holes (the default) | `Matter.ConnectedShape` | `Matter/Amoebots.lean` |
| connectivity = connected (the default) | `Matter.StaysConnected` | `Matter/Amoebots.lean` |
| the goal of the family | `Specs.FormsConvexHull`, read as `Survey.ConvexHullAmoebots.FormsConvexHull` | `Specs/Matter.lean`, `Survey/ConvexHullAmoebots/Goal.lean` |

The family **ignores no axis**: the key `ignore_axes` is absent from
`data/problems/convex-hull-amoebots.json`, so the axes a variant does not fix
take the level-0 value of the axis, and those values are `matterDefaults` in
`Goal.lean`.

## A gap in the specification, recorded

The **specification** of the family, `Specs.FormsConvexHull`, uses the
*ordinary* convex hull of the embedded object: `hullNodes O` is the set of
lattice nodes whose image lies in `convexHull ℝ (embed '' O)`.  The paper's
convex hull is the **strong $\mathcal{O}_\Delta$-hull** ([Daymude2020Hull],
§1.1): the intersection of the six half-planes of the three orientations of the
lattice.  The two differ -- the ordinary convex hull of a lattice object may
have sides in other directions -- and the survey's own glossary describes the
$\mathcal{O}_\Delta$-hull ("the smallest region of the triangular lattice that
contains the object and is bounded by six straight sides parallel to the
lattice's three directions").  The goal of the family is therefore the
specification as it stands; making it the paper's hull is PENDING, in
`MobilityMatters/Specs/Matter.lean`.

## What is missing, in one place

* the **model** of the variant: `MobilityMatters/Survey/ConvexHullAmoebots/Basic.lean`,
  with `model_basic : Formalization.Model`; nothing of the family is stated over
  a model yet;
* the **import** of the goal file in the root module `MobilityMatters.lean`: the
  file itself builds (`lake build MobilityMatters.Survey.ConvexHullAmoebots.Goal`),
  but the root module does not import it yet, so the default build does not
  check it;
* the **assembler of the matter**, from which the model of the variant is
  built: PENDING, `MobilityMatters/Assemble/Matter.lean`;
* the **asynchronous round** measure, the survey's `time` measure ("asynchronous
  rounds", [Daymude2020Hull], §1.1: "An asynchronous round is complete once
  every particle has been activated at least once"), and the relation between
  it and the rounds of the Look–Compute–Move engine: PENDING,
  `MobilityMatters/Matter/LCM.lean`;
* the **moves** measure, which has no slot in `Formalization.Model` (whose
  measures are the number of agents, the number of colours, the memory and the
  time): PENDING, `MobilityMatters/Formalization/Framework.lean`;
* the **strong $\mathcal{O}_\Delta$-hull** of the paper: PENDING,
  `MobilityMatters/Specs/Matter.lean` (see the section above).

The measures that are in place: the round-based time measure `HullTime`
(`Goal.lean`, the least round at which the hull is formed and kept) and the
moves measure `movesOf` (`Goal.lean`, the work of the actions, with
`actionWork` for a single action).

## What is proved

Only the *goal* and its *measures*, in `MobilityMatters/Survey/ConvexHullAmoebots/Goal.lean`:

* the goal of the family **is** the spec predicate `Specs.FormsConvexHull`
  (`formsConvexHull_iff_specs`), and it says that the particles stand on the
  **boundary of the hull** and stay there
  (`formsConvexHull_iff_hullBoundary`, `formsConvexHull_eventuallyConstant`,
  `formsConvexHull_eventuallyForever`);
* the goal on an execution of the Look–Compute–Move engine: `occupiedOf` and
  `ExecGoal`;
* the **time measure** `HullTime` is the least round at which the hull is
  formed and kept (`hullTime_spec`, `hullTime_le`,
  `hullTime_le_of_formsConvexHull`); the **moves measure** is `movesOf`, with
  `actionWork` for the work of a single action and
  `movesOf_eq_zero_of_emptySched`;
* the **defaults** of the family: the assumptions the survey records for the
  variant (`surveyAssumptions`, checked against the generated file by
  `surveyAssumptions_agree`), the level-0 values of the axes the variant does
  not record (`defaultsFor`), and the **standard values** of the family
  (`standardAssumptions`, checked by `standardAssumptions_agree` and
  `basicAssumptions_has_every_axis`); the family ignores no axis
  (`ignoredAxes_no_axis`);
* the **sanity lemmas**: the goal of the family is satisfiable on a trivial
  instance -- the L-shaped object of five nodes, with the single particle on
  the node `(1,1)` in the notch of the L -- where the hull of the object is
  computed (`hullNodes_lObject`) and its boundary is the node `(1,1)`
  (`hullBoundary_lObject`, `formsConvexHull_lObject`); and the goal is not met
  by every run: a particle that stands on a node of the object never forms the
  hull, because the boundary of the hull is *outside* the object
  (`not_formsConvexHull_of_onObject`, `formsConvexHull_not_trivial`).

No result of the survey is proved for this family yet.

[Daymude2020Hull]: https://arxiv.org/abs/1805.06149

## Rows added 6 Nov 2026

| Obligation | Variant | Statement in words | Status |
|---|---|---|---|
| `obligation_Daymude2020Hull_basic_0` | `basic` | The survey records convex hull amoebots [Daymude2020Hull] with $O(B)$ time. | NOT STATED (hub task 190, 22 Nov 2026: `RESULT_NOT_STATED` of `scripts/formalize.py`; Thm 33 needs a visible, impenetrable object, neighbour read/write memory and an initial leader, and the matter engine has none; pending the engine task, hub task 144). Earlier: STATED ONLY — no proof found for the generated obligation. |

## Generator switch — 6 Nov 2026: the team comes from the instance

The models are now `Assemble.MatterTeam.assembleT` (`scripts/generate_models.py`, `MATTER_TEAM_FAMILIES`): an algorithm is one rule for every positive team, and the instance supplies the team (`model_<variant>_teamAt`); the number of particles is the team. The generated obligations are `ClaimT`, `NeedsOmegaTimeT`, `ThetaBoundTimeT`, `QuestionT` and `QuestionOnT` (`scripts/formalize.py`, `amoebot_team_shape`). The sources of the family ([Daymude2020Hull]) are stated for every connected configuration of `n` particles, so the team class of every row is every admitted team (`Bound.finite`). No row of the family was booked before the switch, so no proof is rebound and no row changes status; the lower bounds stay unproved (a lower bound needs a uniform solver in the same model, and none exists for this family yet). The table below is the current status of every generated row; it supersedes the `PENDING model` cells above (the generated models of every variant exist, `Models.lean`).

| obligation | generated shape | team class | status |
|---|---|---|---|
| `obligation_Daymude2020Hull_basic_0` | `ClaimT` | every admitted team (`Bound.finite`) | NOT STATED (hub task 190, 22 Nov 2026: `RESULT_NOT_STATED` of `scripts/formalize.py`; Thm 33 needs a visible, impenetrable object, neighbour read/write memory and an initial leader, and the matter engine has none; pending the engine task, hub task 144). Earlier: STATED ONLY |

## Implementation audit — 6 November 2026

Examined, still **STATED ONLY**: `obligation_Daymude2020Hull_basic_0`.

The object is unrestricted in admission and movement is stationary. The goal and finite team need compatible input restrictions and a solver; no unrestricted uniform solver is established.

These are model/verification findings, not new refutations or proved survey results. Existing historical sections describing models as missing predate `Models.lean`; generated models now exist. No new theorem is claimed in this audit.

## Model repair — 6 November 2026

The particle engine permits expansion and contraction. Object and team feasibility conditions remain open; no result is newly booked. See `proof/amoebot-statement-fixes-2026-11-06.md` for statement changes requested from the generator lane.

## Audit against the source — 20-22 Nov 2026 (hub task 190)

The variant `basic` was compared with [Daymude2020Hull] (arXiv 1805.06149v2; contract of 20 Nov 2026, approved by the coordinator the same day). This section supersedes the status cells of the earlier sections.

| variant | record | status |
|---|---|---|
| `basic` | `Daymude2020Hull_0` (Thm 33, p.30: `O(B)` asynchronous rounds; correctness Thm 25, p.27) | NOT STATED: Thm 33 needs a visible, impenetrable object (p.4), neighbour read/write memory (p.3) and an initial leader adjacent to the object (p.5); the matter engine has none (engine findings E7, E1; contract item C2). The generated `ClaimT` was false over the model by object blindness: one particle cannot tell the object `{(5,5)}` from `{(-5,-5)}`, whose hulls differ. |
| `basic` | optimality `moves`, `time` | unknown in the survey; no declaration; faithful (the paper has no lower bound). |

* The proof of the falsity (`T190.row_false`) was a scratch file (`ownscratch/lane1/t190/Sanity.lean`), read by the coordinator on 20 Nov 2026 (no `sorry`); the file was removed afterwards and is **not** in the library. The claim is therefore recorded as checked once, not as a library theorem.
* `Goal.lean` now has the paper's goal `CoversHullContracted` (p.5: every node of `H(O)` occupied by a contracted particle, from some round on), with `coversHullContracted_hullRun`, `coversHullContracted_not_trivial`, `hull_subset_occupied_of_coversHullContracted` and `coversHullContracted_iff_formsConvexHull` (the two goals agree when every particle is contracted and `|P| = |H(O)|`). The model still reads `FormsConvexHull`; `CoversHullContracted` is not yet the goal of any model.
* The docstring of the generated model lists the paper's assumptions and their Lean reading (`MODEL_NOTES` of `scripts/generate_models.py`).
* Restatement (hub task 144, planned): the goal `CoversHullContracted`; the input (object finite, simply connected, no tunnel of width 1; every particle contracted at the start; a unique leader adjacent to the object; `|P| > log₂ |H(O)|`); time `O(|B(O)|)` on `MatterEpochs`. The case `|P| < |H(O)|` ("maximal partial hull") is not formalised.
* The section "A gap in the specification, recorded" above is out of date: `Specs.FormsConvexHull` reads `oDeltaHullNodes`, the nodes outside the object adjacent to the strong `O_Δ`-hull (checked in the contract for a singleton object).

