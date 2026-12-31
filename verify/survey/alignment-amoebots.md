# Alignment: the status of the family's obligations

The survey's family `alignment-amoebots` (programmable matter) has **1 variant** and
**1 obligation**, all of them recorded in
`MobilityMatters.Formalization.Claims.alignment_amoebots` (generated from
`../MobilityMatters/data/problems/alignment-amoebots.json` by
`scripts/formalize.py`), plus **2 optimality statements** that the generator keeps
as text.

The **goal** of the family, once, and its two measures (`time`, `moves`), are
formalised in `MobilityMatters/Survey/AlignmentAmoebots/Goal.lean`:

| goal variant | the survey's words | the Lean definition | the variants that use it |
|---|---|---|---|
| alignment | "the system should be **aligned** (most particles share an orientation) or not, depending on the **bias**, with high probability in the stationary distribution" | `MobilityMatters.Survey.AlignmentAmoebots.Aligns` (the spec predicate `MobilityMatters.Specs.Aligns`, tagged `-- problem: alignment-amoebots`) | `stochastic` |

The measures: `Survey.AlignmentAmoebots.AlignmentTime` (the first round of the
chain at which the system is aligned, the time of first success of
`MobilityMatters.Common.Goals`) and `Survey.AlignmentAmoebots.Moves` (the total
number of expansions and contractions -- the work -- of the particles of an
execution, counted on the Look–Compute–Move engine of `Common/Round.lean` with the
amoebot system of `Matter/LCM.lean`).

The docstring of `Goal.lean` has the table that says, for the variant, which Lean
component realises each of its assumptions, and which components are still
**PENDING**.

## Status

| status | meaning |
|---|---|
| **PENDING model** | the obligation cannot be stated over a concrete model yet, because the model of its variant does not exist: the family has no model at all (the `Stochastic.lean` file of `MobilityMatters/Survey/AlignmentAmoebots/` is missing, and the assembler of programmable matter, `MobilityMatters/Assemble/Matter.lean`, does not exist). |

**Every row below is PENDING model**: the family has no model, so no obligation can
be discharged here.  (This file never writes *STATED ONLY*: the obligations of this
family are not merely stated, they are not yet stateable.)

**The next step for every row** is the same: write
`MobilityMatters/Survey/AlignmentAmoebots/Stochastic.lean`, with
`model_stochastic : Formalization.Model` assembled from the components of the
variant's axis values (the table in the docstring of `Goal.lean` says which ones),
and then state the obligation there as `stmt_…`, or prove it.

## The obligations

| # | variant | obligation | kind | paper | the bounds of the survey | goal (Lean) | status | note |
|---|---|---|---|---|---|---|---|---|
| 1 | `stochastic` | `obligation_Kedia2022Alignment_stochastic_0` | `Claim` | [Kedia2022Alignment] | time: eventually; moves: not recorded; agents: not recorded; memory: not recorded | `Aligns` | PENDING model | the model of the variant does not exist; the **oriented amoebot system** (the orientation as the light of the particle) and the **Markov chain with its stationary distribution** are PENDING (`MobilityMatters/Matter/LCM.lean`, `MobilityMatters/Common/Round.lean`) |
| 2 | `stochastic` | optimality of the measure `moves` | optimality | — | moves: unknown ("—") | `Aligns` | PENDING model | the survey records the measure as *unknown*, so the generator states no proposition for it; the survey's own words are in the text above |
| 3 | `stochastic` | optimality of the measure `time` | optimality | — | time: unknown ("Mixing time not bounded.") | `Aligns` | PENDING model | the survey records the measure as *unknown*, so the generator states no proposition for it; the mixing time of the chain is not bounded in the survey |

Row 1 is the **obligation** of the family; rows 2 and 3 are the **optimality
statements** the survey records for the two measures of the family.

## The preconditions of the obligation

The result of [Kedia2022Alignment] is stated under preconditions that the model
cannot express, and that are therefore *not* part of the model (`DESIGN.md`):

* the biases: the alignment is obtained for `γ > 29.3(q − 1)` and `λγ` large
  enough (§3.1, Theorem 3), and the non-alignment for `γ` close to `1`
  (§3.3, Theorem 20);
* the lattice must be large enough for the self-intersections by wrap-around not
  to occur (§3.1: `N ≥ (n + 1)²`);
* the configuration must be **simply connected** (connected, no holes) and
  **α-compressed** for the alignment theorem to apply (§3.2, Theorem 11), and
  the system may **disconnect** in the second setting (§4);
* `n` must be sufficiently large, and `q ≥ 2`.

## What is missing, in one place

* the **variant model**: `MobilityMatters/Survey/AlignmentAmoebots/Stochastic.lean`,
  with `model_stochastic : Formalization.Model`; nothing of the family is stated
  over a model yet;
* the **assembler of programmable matter**, from which the models of the variants
  are built: PENDING, `MobilityMatters/Assemble/Matter.lean`;
* the **oriented amoebot system**: the Look–Compute–Move system whose light is the
  orientation of the particle, so that a particle can compare its orientation with
  the orientations of the neighbours it sees: PENDING,
  `MobilityMatters/Matter/LCM.lean` (the system there has a trivial light, the
  particles of the amoebot model being **silent**);
* the **Markov chain and its stationary distribution**: the goal of the family is a
  statement about the stationary distribution of the chain, and the engine of
  `Common/Round.lean` is deterministic and has no coins: PENDING,
  `MobilityMatters/Common/Round.lean`;
* the measure **epochs** of the asynchronous scheduler ("asynchronous rounds",
  the survey's `time` measure): PENDING, `MobilityMatters/Common/Goals.lean`;
* the **work measure** of the amoebot families, which is written here
  (`Survey.AlignmentAmoebots.Moves`) and also in the sibling family
  `shape-formation-amoebots` (`Survey.ShapeFormationAmoebots.roundMoves`): the two
  are to be merged into one, at the **Matter** layer: PENDING,
  `MobilityMatters/Matter/LCM.lean`.

The measures that are in place: the round-based time measure `AlignmentTime`
(`Goal.lean`, built on `FirstTime` of `Common/Goals.lean`) and the work measure
`Moves` (`Goal.lean`, counted on the actions of the engine).

## What is proved

Only the *goal* and its *measures*, in
`MobilityMatters/Survey/AlignmentAmoebots/Goal.lean`:

* the goal of the family **is** the spec predicate `Specs.Aligns`
  (`aligns_iff_specs`), and it is "the property holds with probability at least
  `1 - ε` under `π`" (`aligns_iff_holdsWithProb`);
* the goal is **monotone**: a larger failure probability `ε` is a weaker
  requirement (`aligns_mono_eps`), and a smaller `δ` -- a lower bar for the
  fraction of the particles that must agree -- is a stronger requirement
  (`aligns_mono_delta`);
* the goal on a run of the chain: `EventuallyAligned`, and the **time** measure
  `AlignmentTime` with `alignmentTime_spec` and `alignmentTime_le`;
* the **moves** measure: `ampWork` (the work of one action), `actionOf` (the action
  of a particle in a round), `roundWork` (the work of one round) and `Moves` (the
  work of the first `T` rounds);
* the **defaults** of the family: the assumptions the survey records for the
  variant (`surveyAssumptions`, checked against the generated file by
  `surveyAssumptions_agree`), the level-0 values of the axes the variant does not
  record (`defaultsFor`, with `defaultsFor_are_defaults` and
  `defaultsFor_disjoint`), and the **standard values** of the family
  (`standardAssumptions`, checked by `standardAssumptions_agree`);
* the **inclusions** between the values of the axes the family uses: the
  sequential scheduler is the strong one (`scheduler_sequential_is_strong`), which
  is the weak one (`scheduler_strong_is_weak`); a common direction together with a
  common chirality is a full common orientation
  (`orientation_commonDirection_is_full`); a system that stays connected is
  connected at the two ends (`connectivity_staysConnected_is_connectedAtEnds`);
* the **sanity lemmas**: the goal of the family is satisfiable on a trivial
  instance -- the `n` particles all carrying the same orientation
  (`alignedConfig_aligned`, `aligns_of_aligned`, `aligns_of_alignedConfig`) -- the
  **moves** measure is `0` when no particle ever acts (`moves_idle`), and the goal
  is not met by every distribution: two particles carrying two different
  orientations are not aligned (`OrientationCount_splitConfig`,
  `not_aligned_splitConfig`, `not_aligns_of_not_aligned`,
  `not_aligns_of_splitConfig`).

No result of the survey is proved for this family yet.

[Kedia2022Alignment]: https://arxiv.org/abs/2207.07956

## Rows added 6 Nov 2026

| Obligation | Variant | Statement in words | Status |
|---|---|---|---|
| `obligation_Kedia2022Alignment_stochastic_0` | `stochastic` | The survey records alignment amoebots [Kedia2022Alignment] with eventual success. | STATED ONLY — no proof found for the generated obligation. |

## Generator switch — 6 Nov 2026: the team comes from the instance

The models are now `Assemble.MatterTeam.assembleT` (`scripts/generate_models.py`, `MATTER_TEAM_FAMILIES`): an algorithm is one rule for every positive team, and the instance supplies the team (`model_<variant>_teamAt`); the number of particles is the team. The generated obligations are `ClaimT`, `NeedsOmegaTimeT`, `ThetaBoundTimeT`, `QuestionT` and `QuestionOnT` (`scripts/formalize.py`, `amoebot_team_shape`). The sources of the family ([Kedia2022Alignment]) are stated for every connected configuration of `n` particles, so the team class of every row is every admitted team (`Bound.finite`). No row of the family was booked before the switch, so no proof is rebound and no row changes status; the lower bounds stay unproved (a lower bound needs a uniform solver in the same model, and none exists for this family yet). The table below is the current status of every generated row; it supersedes the `PENDING model` cells above (the generated models of every variant exist, `Models.lean`).

| obligation | generated shape | team class | status |
|---|---|---|---|
| `obligation_Kedia2022Alignment_stochastic_0` | `ClaimT` | every admitted team (`Bound.finite`) | STATED ONLY |

## Implementation audit — 6 November 2026

Examined, still **STATED ONLY**: `obligation_Kedia2022Alignment_stochastic_0`.

δ is an unrestricted real in admitted instances; taking δ negative demands more agreeing particles than the team has. A formal proof of this model obstruction was not attempted; it would not establish the stochastic survey result. Probability and parameter-domain semantics need repair.

These are model/verification findings, not new refutations or proved survey results. Existing historical sections describing models as missing predate `Models.lean`; generated models now exist. No new theorem is claimed in this audit.

## Model repair — 6 November 2026

Admission now requires 0 ≤ δ ≤ 1 and the particle engine permits expansion and contraction. The stochastic semantics and paper-specific parameter conditions remain open; no result is newly booked. See `proof/amoebot-statement-fixes-2026-11-06.md` for statement changes requested from the generator lane.

## Audit against the source — 20-22 Nov 2026 (hub task 167)

The variant `stochastic` was compared with [Kedia2022Alignment] again (contract of 20 Nov 2026, approved by the coordinator the same day; first audit: hub task 131).

| variant | record | status |
|---|---|---|
| `stochastic` | `Kedia2022Alignment_0` | NOT STATED (stationary-distribution results of a randomised chain, Thms 11, 20, 24; audit 131, re-audited 167: faithful as a record). |
| `stochastic` | optimality `moves`, `time` | unknown in the survey; no declaration (survey data; [Kedia2022Alignment] §3 p. 8: no convergence bounds). |

* Model: `space := .twoD` since this audit (a label; the family does not read the `space` or `mechanism` axis). The docstring of the generated model lists the paper's assumptions and their Lean reading (`MODEL_NOTES` of `scripts/generate_models.py`).
* The generated model reads the deterministic `AlignmentTask`, which every run meets at round 0; only the connectivity clause separates algorithms. Sanity `T167.sanity` (some algorithm solves an admitted instance, some algorithm fails on one) is a scratch proof (`ownscratch/lane3/t167/Sanity.lean`), not a library theorem.
* `Goal.lean`: stale PENDING pointers corrected (docstrings only). Not done here, recorded by the automated review: the docstrings of `EventuallyAligned` and `AlignmentTime` describe a first-hitting reading that is not the paper's stationary claim; `Specs.Aligns` does not ask `π` to be a distribution; Thm 20 (non-alignment) has no status line.
