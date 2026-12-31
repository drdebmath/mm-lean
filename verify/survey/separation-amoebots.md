# Separation of coloured particles: the status of the family's obligations

The survey's family `separation-amoebots` (model **programmable matter**) has
**1 variant** (`stochastic`, the **standard** one) and the obligations the
survey records for it.  The obligations themselves are in
`MobilityMatters/Formalization/Claims.lean`, namespace
`Claims.separation_amoebots` (generated from
`../MobilityMatters/data/problems/separation-amoebots.json` by
`scripts/formalize.py`).

The **goal** of the family, its two readings, its two measures (`time`,
`moves`) and its **defaults** are formalised in
`MobilityMatters/Survey/SeparationAmoebots/Goal.lean`:

| goal | the Lean definition | the variant that uses it |
|---|---|---|
| the system is **compressed and separated** in the stationary distribution | `Survey.SeparationAmoebots.Separates`, the spec predicate `Specs.SeparatesColours` (tagged `-- problem: separation-amoebots`) | `stochastic` (**standard**) |
| the system is **compressed and integrated** (the colours mixed) in the stationary distribution | `Survey.SeparationAmoebots.Integrates` | `stochastic` (**standard**) |
| the goal of the variant: separation in the **separation regime**, integration in the **integration regime** | `Survey.SeparationAmoebots.GoalStochastic` | `stochastic` (**standard**) |

The two readings are the two outcomes of the **one** rule of
[Cannon2019Separation] (Algorithm 1): with a colour bias `γ > 4^{5/4} ≈ 5.66`
the system separates, and with `γ` very close to one (between `79/81` and
`81/79`) it is integrated.  The two regimes of the biases are **disjoint**
(`regimes_disjoint`), so the goal asks for one behaviour or the other.

The measures: `Survey.SeparationAmoebots.SeparationTime` (the round at which
the system is separated, the time of first success of
`MobilityMatters/Common/Goals.lean`) and `Survey.SeparationAmoebots.Moves` (the
total number of expansions and contractions -- the **work** -- of the
particles).  The survey records **no bound** on either measure for this family
("Mixing time not bounded"; the moves are "unknown"), and the **epoch** measure
of the asynchronous scheduler is PENDING
(`MobilityMatters/Common/Goals.lean`).

The docstring of `Goal.lean` has the table that says, for the variant, which
Lean component realises each of its assumptions.

## Status

| status | meaning |
|---|---|
| **PENDING model** | the obligation cannot be discharged yet: the model of its variant does not exist.  The goal and the measures of the family are formalised in `Goal.lean`; what is missing is the model of the *stochastic* goal (`MobilityMatters/Survey/SeparationAmoebots/Models.lean` has only the deterministic reading assembled by `MobilityMatters/Assemble/Matter.lean`), the coloured amoebot system (`MobilityMatters/Matter/LCM.lean`), the Markov chain and its stationary distribution (`MobilityMatters/Common/Round.lean`), and the rule of the paper. |

**Every row below is PENDING model**: the *stochastic* model of the family -- the
one that speaks of the **stationary distribution** of the particles' Markov
chain -- does not exist, so no obligation can be discharged here.  (This file
never writes *STATED ONLY*: the obligations of this family are not merely
stated, they are not yet stateable.)  The **assembler** of programmable matter
and the **generated** model of the variant now exist
(`MobilityMatters/Assemble/Matter.lean`,
`MobilityMatters/Survey/SeparationAmoebots/Models.lean`, with
`model_stochastic` and the check `model_stochastic_assumptions` that its
assumptions are the ones the survey records); that model reads the goal in its
**deterministic** form (`Assemble.Matter.SeparationTask`: "in some round, the
configuration is `α`-compressed and has at most `h` neighbouring pairs of
particles of different colours"), which is the *temporal* reading of the
specification, not the *stochastic* one of the survey.

**The next step for every row** is the same: write
`MobilityMatters/Survey/SeparationAmoebots/Proofs.lean`, with the obligation
stated over a model of the **stochastic** goal, or prove it.

## The obligations

| # | variant | obligation | kind | paper | the bounds of the survey | the goal (Lean) | status | note |
|---|---|---|---|---|---|---|---|---|
| 1 | `stochastic` | `obligation_Cannon2019Separation_stochastic_0` | `Claim` | [Cannon2019Separation] | agents —; memory —; time `\text{eventually}` | `GoalStochastic` | PENDING model | the *stochastic* model of the variant does not exist; the **coloured amoebot system**, the **rule of the paper** and the **Markov chain with its stationary distribution** are PENDING (`MobilityMatters/Matter/LCM.lean`, `MobilityMatters/Common/Round.lean`) |

## The preconditions of the obligation

The result of [Cannon2019Separation] is stated under preconditions that the
model cannot express, and that are therefore *not* part of the model
(`DESIGN.md`):

* the **biases** of the rule: the separation needs `λ > 1`,
  `γ > 4^{5/4} = 4√2 ≈ 5.66` and `λγ > 2(2+√2)e^{0.0003} ≈ 6.83`
  ([Cannon2019Separation], Corollary 7.11); the integration needs `λ > 1`,
  `79/81 < γ < 81/79` and `λ(γ+1) > 2(2+√2)e^{0.00003} ≈ 6.83`
  (Corollary 8.7).  The two regimes are `Survey.SeparationAmoebots.SeparationRegime`
  and `Survey.SeparationAmoebots.IntegrationRegime` in Lean, and the threshold of
  the colour bias is `Survey.SeparationAmoebots.colourBiasThreshold`;
* the size of the system: there is an `n∗` such that the result holds for every
  `n ≥ n∗` ([Cannon2019Separation], Theorem 7.9, Corollary 7.11).

The biases are parameters of the Markov chain -- the rule takes them as its
input -- and not values of any axis of the model *programmable matter*; the size
of the system is a precondition of the theorem.  Both belong to the obligation
and not to the model.

## The records that `Claims.lean` states as text only

The survey records three more things for this family that the generator could
not turn into a proposition: the two **optimality** claims record no exact
value, and the **open question** is a question about the mixing time, which the
model does not name a measure for.  They are listed here so that no record of
the survey is lost; the survey's own words are in `Claims.lean`.

| # | variant | record | kind | paper | what the survey records | status |
|---|---|---|---|---|---|---|
| 2 | `stochastic` | — (no proposition in `Claims.lean`) | optimality | — | the measure `moves` is **unknown** | PENDING model |
| 3 | `stochastic` | — (no proposition in `Claims.lean`) | optimality | — | the measure `time` is **unknown**; "Mixing time not bounded" | PENDING model |
| 4 | `stochastic` | `open_stochastic_separation_amoebots_0` (recorded as `True`) | open question | — | bounds on the convergence (mixing) time | PENDING model |

## The components of the variant

| assumption value | the Lean component | file |
|---|---|---|
| memory = constant | `Matter.ConstantMemoryRule` | `Matter/Amoebots.lean` |
| scheduler = sequential | `Matter.SequentialScheduler`, `Schedule.IsSequential` | `Matter/Amoebots.lean`, `Common/Schedule.lean` |
| algorithm = randomized | `Matter.RandomizedRule` | `Matter/Amoebots.lean` |
| orientation = none (the default) | `Matter.NoOrientation` | `Matter/Amoebots.lean` |
| shape = holes (the default) | `Matter.ConnectedShape` | `Matter/Amoebots.lean` |
| connectivity = connected (the default) | `Matter.StaysConnected` | `Matter/Amoebots.lean` |
| the **coloured** amoebot system (the colour as the light of the particle) | **PENDING** | `Matter/LCM.lean` |
| the **rule** of [Cannon2019Separation] (Algorithm 1: the step, the swap, the biases `λ` and `γ`) | **PENDING** | `Matter/LCM.lean` |
| the **Markov chain** and its stationary distribution | **PENDING** | `Common/Round.lean` |
| the **goal** of the family | `Specs.SeparatesColours`, read as `Separates` / `Integrates` / `GoalStochastic` | `Specs/Matter.lean`, `Survey/SeparationAmoebots/Goal.lean` |
| the **model** of the variant (the deterministic reading) | `Survey.SeparationAmoebots.Models.model_stochastic` | `Survey/SeparationAmoebots/Models.lean`, `Assemble/Matter.lean` |

## What is missing, in one place

* the **model of the stochastic goal**: the survey's goal is a statement about
  the **stationary distribution** of the particles' Markov chain, and the
  generated model of the variant reads the goal in its deterministic form; the
  model of the *stochastic* goal is PENDING,
  `MobilityMatters/Survey/SeparationAmoebots/`;
* the **coloured amoebot system** (`MobilityMatters/Matter/LCM.lean`): the
  system `Matter.amoebaSystem` has `Light := Unit` and the particles of the
  amoebot model are **silent** ([DAngelo2020Silent]), but the particles of this
  family see the **colour** of their neighbours
  ([Cannon2019Separation], §2.3);
* the **rule** of the paper, Algorithm 1: the *step* and the *swap* moves with
  the two biases `λ` and `γ`, and the local checks (Properties 1 and 2) that
  keep the system connected and hole-free;
* the **Markov chain and its stationary distribution**
  (`MobilityMatters/Common/Round.lean`): the goal of this family is a
  statement about the stationary distribution of the chain, and the engine of
  `Common/Round.lean` has no notion of one yet;
* the **randomized engine**: the coins of the particles and the probability
  semantics of the guarantees ("with probability at least `1 - ε`"): PENDING,
  `MobilityMatters/Common/Round.lean`;
* the **epoch measure** of the asynchronous scheduler
  (`MobilityMatters/Common/Goals.lean`), next to `FirstTime` and `StopTime`.

The measures that are in place: the round-based time measure `SeparationTime`
(`Goal.lean`, built on `FirstTime` of `Common/Goals.lean`) and the moves measure
`Moves` (the expansions and contractions of the particles, counted on the
actions of the amoebot system).

## What is proved

Only the *goal* and its *measures*, in
`MobilityMatters/Survey/SeparationAmoebots/Goal.lean`:

* the goal of the family **is** the specification `Specs.SeparatesColours`
  (`separates_iff_specs`, `separates_iff_holdsWithProb`), and the goal of the
  variant is the goal of the family read with the two regimes of the biases
  (`goalStochastic_iff`);
* the two regimes of the biases are **disjoint** (`regimes_disjoint`);
* the goal is **monotone**: a larger failure probability `ε` is a weaker
  requirement (`separates_mono_eps`), and tolerating more mixed pairs is a
  weaker one as well (`separatedAt_mono_h`, `separates_mono_h`);
* the **time** measure is the time of first success and the least one
  (`separationTime_spec`, `separationTime_min`);
* the **moves** measure is not vacuous: an execution in which no particle ever
  acts does no work (`moves_idle`);
* the **inclusions** between the values of the axes the family uses: the
  sequential scheduler is the strong one (`scheduler_sequential_is_strong`),
  which is the weak one (`scheduler_strong_is_weak`); a common direction
  together with a common chirality is a full common orientation
  (`orientation_commonDirection_is_full`); a simply connected shape is a
  connected one (`shape_simplyConnected_is_connected`); a system that stays
  connected is connected at the two ends
  (`connectivity_staysConnected_is_connectedAtEnds`);
* the **defaults** of the family: the assumptions the survey records for the
  variant (`surveyAssumptions`, checked against the generated file by
  `surveyAssumptions_agree`), the level-`0` values of the axes the variant does
  not record (`defaultsFor`, `defaultsFor_are_defaults`), and the **standard
  values** of the family (`standardAssumptions`, checked by
  `standardAssumptions_agree` and `standardAssumptions_has_every_axis`); the
  family ignores no axis (`ignoredAxes`, `ignoredAxes_empty`);
* the **mixed pairs** of a configuration: two neighbouring particles of two
  different colours give one (`heteroPairs_of_adj_diff`,
  `heteroPairs_pair_ge`), and a configuration of one particle gives none
  (`heteroPairs_eq_zero_of_no_adj`, `heteroPairs_singleton`);
* the **perimeter** of a configuration of one particle (`perimeter_singleton`,
  `minPerimeter_one`) and the **minimum** possible perimeter of a configuration
  of two particles (`minPerimeter_two_lower`);
* the **sanity lemmas**: the goal of the family is met on a trivial instance
  -- one particle, of the colour `c₁`, which is compressed and has no mixed
  pair (`singletonConfig_separated`, `separates_of_separated`,
  `goalStochastic_singleton`) -- and it is not met by every distribution: two
  particles of two different colours on two neighbouring nodes have one mixed
  pair, and are not separated (`pairConfig_not_separated`,
  `not_separates_of_not_separated`, `goalStochastic_not_trivial`); the same for
  the integration reading (`pairConfig_integrated`, `integrates_of_integrated`,
  `not_integrates_of_not_integrated`).

No result of the survey is proved for this family yet.

[Cannon2019Separation]: https://arxiv.org/abs/1805.04599
[DAngelo2020Silent]: https://arxiv.org/abs/2005.11538

## Rows added 6 Nov 2026

| Obligation | Variant | Statement in words | Status |
|---|---|---|---|
| `obligation_Cannon2019Separation_stochastic_0` | `stochastic` | The survey records separation amoebots [Cannon2019Separation] with eventual success. | STATED ONLY — no proof found for the generated obligation. |
| `open_stochastic_separation_amoebots_0` | `stochastic` | Bounds on the convergence (mixing) time. | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |

## Generator switch — 6 Nov 2026: the team comes from the instance

The models are now `Assemble.MatterTeam.assembleT` (`scripts/generate_models.py`, `MATTER_TEAM_FAMILIES`): an algorithm is one rule for every positive team, and the instance supplies the team (`model_<variant>_teamAt`); the number of particles is the team. The generated obligations are `ClaimT`, `NeedsOmegaTimeT`, `ThetaBoundTimeT`, `QuestionT` and `QuestionOnT` (`scripts/formalize.py`, `amoebot_team_shape`). The sources of the family ([Cannon2019Separation]) are stated for every connected configuration of `n` particles, so the team class of every row is every admitted team (`Bound.finite`). No row of the family was booked before the switch, so no proof is rebound and no row changes status; the lower bounds stay unproved (a lower bound needs a uniform solver in the same model, and none exists for this family yet). The table below is the current status of every generated row; it supersedes the `PENDING model` cells above (the generated models of every variant exist, `Models.lean`).

| obligation | generated shape | team class | status |
|---|---|---|---|
| `obligation_Cannon2019Separation_stochastic_0` | `ClaimT` | every admitted team (`Bound.finite`) | STATED ONLY |
| `open_stochastic_separation_amoebots_0` | `True` | — | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True) |

## Implementation audit — 6 November 2026

Examined, still **STATED ONLY**: `obligation_Cannon2019Separation_stochastic_0`.

The model admits unrestricted α, colour and heterogeneity parameters and uses stationary movement; the stochastic result requires probability semantics and appropriate parameter assumptions. No uniform solver is established.

These are model/verification findings, not new refutations or proved survey results. Existing historical sections describing models as missing predate `Models.lean`; generated models now exist. No new theorem is claimed in this audit.

## Model repair — 6 November 2026

Admission now requires α > 1 and the particle engine permits expansion and contraction. Colour, heterogeneity, bias and probability assumptions remain open; the model is deterministic all-runs reachability, not the stochastic result. See `proof/amoebot-statement-fixes-2026-11-06.md` for statement changes requested from the generator lane.
