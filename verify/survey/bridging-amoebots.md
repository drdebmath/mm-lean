# Bridging (`bridging-amoebots`): the status of the family's obligations

Family: "Bridging" (`../MobilityMatters/data/problems/bridging-amoebots.json`), model
`programmable-matter`.  One variant: `stochastic` ("Markov chain, sequential"), the
**standard** one.  Two obligations, both of them recorded in
`MobilityMatters.Formalization.Claims.bridging_amoebots` (generated from
`../MobilityMatters/data/problems/bridging-amoebots.json` by `scripts/formalize.py`).

The problem: a finite **system** of **particles** occupies the **nodes** of the
**triangular lattice**; the nodes are either **land** or **gap**; the particles must
form a **bridge** that joins two fixed **sites** across the gap, balancing a short
path between the sites against the cost of the particles that hang over the gap.  The
algorithm of the survey is a **Markov chain** on the configurations of the system, run
by a **sequential** scheduler, with **constant memory** and **randomized** moves, and
the goal is a statement about its **stationary distribution**
([AndresArroyo2018Bridging], §1.2, §1.3 and §3).

**The goal and the measures are formalised**, once, in
`MobilityMatters/Survey/BridgingAmoebots/Goal.lean`:

* the goal, one definition per goal variant, on top of
  `MobilityMatters/Common/Goals.lean` and `MobilityMatters/Common/Round.lean`:
  `GoalStochastic` -- the stationary distribution is concentrated on the bridges with
  probability at least `1 - ε`;
* the spec predicate of the family, `MobilityMatters.Specs.Bridges` (the one tagged
  `-- problem: bridging-amoebots`), is **reused**, not restated: `GoalStochastic` *is*
  that predicate (`goalStochastic_iff_specs`), and it is the concentration of the
  distribution on the **bridges** (`goalStochastic_iff_holdsWithProb`), the bridges
  being the configurations that contain both sites and are connected (`IsBridge`,
  `isBridge_iff`);
* the temporal reading of the goal, `BridgeGoal` ("from some round on the
  configuration of the particles is a bridge"), and the goal read on an execution of
  the Look–Compute–Move engine, `ExecBridgeGoal` (the configuration of the particles
  being `amoebaConfig`, the set of the nodes occupied by the *tails* of the
  particles);
* the measures: the **time** (`BridgingTime`, built on
  `MobilityMatters.Goals.FirstTime`, and `asyncRounds`, the number of asynchronous
  rounds that `k` activations of `n` particles span, with
  `le_asyncRounds_mul` and `asyncRounds_mul_lt`), and the **moves**
  (`moveCount`, `roundMoves`, `totalMoves`: the total number of expansions and
  contractions);
* the **defaults**: the family ignores no axis, so the axes the variant does not
  record take the level-0 value of the axis (`defaults`), and the assumptions of the
  variant are exactly those of `Claims.bridging_amoebots.assumptions_stochastic`
  (`stochasticAssumptions_agrees_with_claims`, `standardAssumptions_agrees_with_claims`,
  `stochasticAssumptions_has_every_axis`);
* the sanity lemmas: the goal is met on the trivial instance -- two particles on two
  neighbouring nodes, the two sites being those two nodes -- and it is not met by
  every distribution: a system that stands on one node only is never a bridge
  (`trivialConfig_isBridge`, `trivialConfig_connected`, `trivialInstance`,
  `trivialInstance_valid`, `trivialInstance_goal`, `goalStochastic_satisfiable`,
  `bridgeGoal_trivial`, `not_holdsWithProb_single`, `goalStochastic_not_trivial`,
  `goalStochastic_not_trivial_of_all`, `not_bridgeGoal_single`).

**The models of the variants are missing.**  Every obligation of the survey is a
statement over a `Formalization.Model` of one variant
(`MobilityMatters/Formalization/Framework.lean`), and no such model exists yet: it is
PENDING, in `MobilityMatters/Survey/BridgingAmoebots/Stochastic.lean`.  So every
obligation below is **PENDING model**: the goal it is about is stated and
machine-checked, but the model that would make the obligation a proposition about
algorithms is not written yet.

(The module `MobilityMatters/Survey/BridgingAmoebots/Goal.lean` is *not* yet imported
by `MobilityMatters.lean`, which this task is not allowed to edit; it builds on its
own with `lake build MobilityMatters.Survey.BridgingAmoebots.Goal`.)

## Status

| status | meaning |
|---|---|
| **PENDING model** | the obligation cannot be stated over a concrete model yet, because the model of its variant does not exist: the family has no model at all (the `Stochastic.lean` file of `MobilityMatters/Survey/BridgingAmoebots/` is missing, and the assembler of programmable matter, `MobilityMatters/Assemble/Matter.lean`, does not exist). |

**Every row below is PENDING model**: the only variant of the family has no model
yet, so no obligation can be discharged here.  (This file never writes *STATED ONLY*:
the obligations of this family are not merely stated, they are not yet stateable.)

**The next step for every row** is the same: write
`MobilityMatters/Survey/BridgingAmoebots/Stochastic.lean`, with
`model_stochastic : Formalization.Model` assembled from the components of the
variant's axis values (the table in the docstring of `Goal.lean` says which ones), and
then state the obligation there as `stmt_…`, or prove it.

## The obligations

| # | variant | obligation | kind | paper | the bounds of the survey | goal (Lean) | status | note |
|---|---|---|---|---|---|---|---|---|
| 1 | `stochastic` | `obligation_AndresArroyo2018Bridging_stochastic_0` | `Claim` | [AndresArroyo2018Bridging] | time: eventually (the mixing time is not bounded); agents, colours, memory: — | `GoalStochastic` | NOT STATED (hub tasks 131 and 174, 20 Nov 2026: stationary-distribution result of a randomised chain; the deterministic reading is false over `model_stochastic`, one particle and two distinct sites, scratch `T131.bridging_row_false`; `RESULT_NOT_STATED`). Before: PENDING model | the model of the variant does not exist; the **randomized engine** is PENDING (`MobilityMatters/Common/Round.lean`) and the **Markov chain** and its **stationary distribution** are PENDING (`MobilityMatters/Matter/LCM.lean`) |
| 2 | `stochastic` | `obligation_Oh2024Bridge_stochastic_1` | `Claim` | [Oh2024Bridge] | time: eventually; agents, colours, memory: — | `GoalStochastic` | NOT STATED (hub tasks 131 and 174, 20 Nov 2026: stationary-distribution result of a randomised chain; the deterministic reading is false over `model_stochastic`, one particle and two distinct sites, scratch `T131.bridging_row_false`; `RESULT_NOT_STATED`). Before: PENDING model | the model of the variant does not exist; the goal of this row is the same as the goal of row 1, but the result is about the **single** bridge that forms, which the specification of the family does not yet express |

The two obligations are the two rows of the table; there is no third row, because the
survey records **no** open question for this family.

## The bounds that the generator kept as text

The two results of the survey give no bound that the model can state: the generator
could not read the measures off the survey's own text, so it leaves all four
measures unconstrained (`Bound.finite`) and keeps the survey's words in the comment
above each obligation.  The **optimality** claims of the family are not obligations
either: the survey records the measure `moves` as **unknown** ("—") and the measure
`time` as **unknown** ("Mixing time not bounded"), so the generator states no
proposition for them.

## What is missing, in one place

* the **model of the variant**: `MobilityMatters/Survey/BridgingAmoebots/Stochastic.lean`,
  with `model_stochastic : Formalization.Model`; nothing of the family is stated over
  a model yet;
* the **assembler of programmable matter**, from which the models of the variants are
  built: PENDING, `MobilityMatters/Assemble/Matter.lean`;
* the **randomized engine**: the coins of the particles and the probability semantics
  of the guarantees ("with high probability", i.e. with probability at least `1 - ε`):
  PENDING, `MobilityMatters/Common/Round.lean`;
* the **Markov chain** of [AndresArroyo2018Bridging] (§3.1), the **stationary
  distribution** `π` and the relation between the steps of the chain and the rounds of
  the engine: PENDING, `MobilityMatters/Matter/LCM.lean`;
* the **weighted perimeter** `p(σ, c)`, the **gap perimeter** `g(σ)` and the
  **α-factor** balance of the paper ("any `σ ∈ Σ*` has weighted perimeter within an
  `α`-factor of its minimum", §1.3): PENDING, `MobilityMatters/Specs/Matter.lean`,
  where the *unweighted* perimeter and its minimum already live;
* the **single bridge** of [Oh2024Bridge], which the specification of the family
  (`Specs.Bridges`) does not express: PENDING, `MobilityMatters/Specs/Matter.lean`.

The measures that are in place: the round-based time measure `BridgingTime` and the
asynchronous-round measure `asyncRounds` (`Goal.lean`, built on `FirstTime` of
`Common/Goals.lean`), and the moves measure `totalMoves` (`Goal.lean`).

## What is proved

Only the *goal* and its *measures*, in `MobilityMatters/Survey/BridgingAmoebots/Goal.lean`:

* the goal of the variant **is** the spec predicate `Specs.Bridges`
  (`goalStochastic_iff_specs`), and it is the concentration of the stationary
  distribution on the bridges (`goalStochastic_iff_holdsWithProb`), the bridge being
  the configuration that contains both sites and is connected (`isBridge_iff`);
* the temporal reading of the goal, `BridgeGoal`, is an "eventually forever" goal
  (`bridgeGoal_iff`), it is met by a run whose configuration is always a bridge
  (`bridgeGoal_of_const`) and it is not met by a run whose configuration never is
  (`not_bridgeGoal_single`); the goal on an execution of the Look–Compute–Move engine
  is `ExecBridgeGoal`;
* the **terrain**: a location is over the gap exactly when it is not on the land
  (`overGap_iff_not_land`);
* the **measure** `time` is the first success (`bridgingTime_spec`,
  `bridgingTime_min`) and the number of asynchronous rounds is `⌈k / n⌉`
  (`asyncRounds_zero`, `le_asyncRounds_mul`, `asyncRounds_mul_lt`); the **measure**
  `moves` counts the expansions and the contractions round by round
  (`moveCount`, `totalMoves_zero`, `totalMoves_succ`);
* the **defaults** of the family: the assumptions the survey records for the variant
  (`stochasticAssumptions`, checked against the generated file by
  `stochasticAssumptions_agrees_with_claims`), the level-0 values of the axes the
  variant does not record (`defaults`), the **standard values** of the family
  (`standardAssumptions`), and the fact that the family ignores no axis
  (`ignoredAxes_no_axis`, `standardAssumptions_no_ignored_axis`);
* the **sanity lemmas**: the goal is satisfiable on a trivial instance -- two
  particles on two neighbouring nodes, the two sites being those two nodes
  (`trivialConfig_isBridge`, `trivialConfig_connected`, `trivialInstance`,
  `trivialInstance_valid`, `trivialInstance_goal`, `goalStochastic_satisfiable`,
  `bridgeGoal_trivial`) -- and it is not met by every distribution: a system that
  stands on one node only is never a bridge (`not_holdsWithProb_single`,
  `goalStochastic_not_trivial`, `goalStochastic_not_trivial_of_all`,
  `not_bridgeGoal_single`).

No result of the survey is proved for this family yet.

[AndresArroyo2018Bridging]: https://arxiv.org/abs/1709.02425
[Oh2024Bridge]: https://arxiv.org/abs/2408.10830

## Rows added 6 Nov 2026

| Obligation | Variant | Statement in words | Status |
|---|---|---|---|
| `obligation_AndresArroyo2018Bridging_stochastic_0` | `stochastic` | The survey records bridging amoebots [AndresArroyo2018Bridging] with eventual success. | NOT STATED (hub tasks 131 and 174, 20 Nov 2026: stationary-distribution result of a randomised chain; the deterministic reading is false over `model_stochastic`, one particle and two distinct sites, scratch `T131.bridging_row_false`; `RESULT_NOT_STATED`). Before: STATED ONLY — no proof found for the generated obligation. |
| `obligation_Oh2024Bridge_stochastic_1` | `stochastic` | The survey records bridging amoebots [Oh2024Bridge] with eventual success. | NOT STATED (hub tasks 131 and 174, 20 Nov 2026: stationary-distribution result of a randomised chain; the deterministic reading is false over `model_stochastic`, one particle and two distinct sites, scratch `T131.bridging_row_false`; `RESULT_NOT_STATED`). Before: STATED ONLY — no proof found for the generated obligation. |

## Generator switch — 6 Nov 2026: the team comes from the instance

The models are now `Assemble.MatterTeam.assembleT` (`scripts/generate_models.py`, `MATTER_TEAM_FAMILIES`): an algorithm is one rule for every positive team, and the instance supplies the team (`model_<variant>_teamAt`); the number of particles is the team. The generated obligations are `ClaimT`, `NeedsOmegaTimeT`, `ThetaBoundTimeT`, `QuestionT` and `QuestionOnT` (`scripts/formalize.py`, `amoebot_team_shape`). The sources of the family ([AndresArroyo2018Bridging], [Oh2024Bridge]) are stated for every connected configuration of `n` particles, so the team class of every row is every admitted team (`Bound.finite`). No row of the family was booked before the switch, so no proof is rebound and no row changes status; the lower bounds stay unproved (a lower bound needs a uniform solver in the same model, and none exists for this family yet). The table below is the current status of every generated row; it supersedes the `PENDING model` cells above (the generated models of every variant exist, `Models.lean`).

| obligation | generated shape | team class | status |
|---|---|---|---|
| `obligation_AndresArroyo2018Bridging_stochastic_0` | `ClaimT` | every admitted team (`Bound.finite`) | NOT STATED (hub tasks 131 and 174, 20 Nov 2026: stationary-distribution result of a randomised chain; the deterministic reading is false over `model_stochastic`, one particle and two distinct sites, scratch `T131.bridging_row_false`; `RESULT_NOT_STATED`). Before: STATED ONLY |
| `obligation_Oh2024Bridge_stochastic_1` | `ClaimT` | every admitted team (`Bound.finite`) | NOT STATED (hub tasks 131 and 174, 20 Nov 2026: stationary-distribution result of a randomised chain; the deterministic reading is false over `model_stochastic`, one particle and two distinct sites, scratch `T131.bridging_row_false`; `RESULT_NOT_STATED`). Before: STATED ONLY |

## Implementation audit — 6 November 2026

Examined, still **STATED ONLY**: `obligation_AndresArroyo2018Bridging_stochastic_0`, `obligation_Oh2024Bridge_stochastic_1`.

The sites are unrestricted in admission, movement is stationary, and the probabilistic bridging result requires semantics absent from the deterministic task. No uniform solver for the generated claims is established.

These are model/verification findings, not new refutations or proved survey results. Existing historical sections describing models as missing predate `Models.lean`; generated models now exist. No new theorem is claimed in this audit.

## Model repair — 6 November 2026

The particle engine permits expansion and contraction. Site restrictions and stochastic semantics remain open; the current deterministic goal does not encode the stochastic guarantee. See `proof/amoebot-statement-fixes-2026-11-06.md` for statement changes requested from the generator lane.

Audit #174 (20 Nov 2026): stochastic, records 1-4 FAITHFUL (re-audit of #131): [AndresArroyo2018Bridging] and [Oh2024Bridge] stay NOT STATED (stationary-distribution results of randomised chains); optimality moves/time unknown, no declaration (survey data). The model `model_stochastic` (`Survey/BridgingAmoebots/Models/Stochastic.lean`, deterministic amoebot engine `Assemble.Matter.Amoebot.assembleT`) reads the temporal `ExecBridgeGoal`, not `GoalStochastic`; the sections above that call the model PENDING predate it. Model axes `space`/`mechanism` are labels the family does not read (174 M1): `space := .twoD` (the triangular lattice), MODEL_NOTES line on mechanism; `model_stochastic.assumptions` unchanged. Goal.lean docstring G1 (stale model path, retired Assemble/Search.lean) fixed.
