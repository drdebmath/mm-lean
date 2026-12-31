# Compression: the status of the family's obligations

The survey's family `compression-amoebots` (programmable matter) has **1 variant**
and the obligations the survey records for it.  The obligations themselves are in
`MobilityMatters/Formalization/Claims.lean`, namespace
`Claims.compression_amoebots` (generated from
`../MobilityMatters/data/problems/compression-amoebots.json` by
`scripts/formalize.py`).

The **goal** of the family, once, and its two measures (`time`, `moves`) are
formalised in `MobilityMatters/Survey/CompressionAmoebots/Goal.lean`:

| goal variant | the survey's words | the Lean definition | the variants that use it |
|---|---|---|---|
| compression (the variant `stochastic`) | "the system is **α-compressed** (its perimeter at most `α` times the minimum possible) with probability at least `1 - ε`" | `MobilityMatters.Survey.CompressionAmoebots.Compresses` (the spec predicate `MobilityMatters.Specs.Compresses`, tagged `-- problem: compression-amoebots`) | `stochastic` (**standard**) |

The family has **one** goal variant and so **one** goal: `Compresses α ε π` is
`Specs.Compresses α ε π`, that is, "the configuration is `α`-compressed with
probability at least `1 - ε` in the stationary distribution `π`".  The
`α`-compression of a single configuration is
`Survey.CompressionAmoebots.AlphaCompressed`: its perimeter is at most `α` times
the minimum possible perimeter of a configuration of the same number of
particles -- the definition of [Cannon2016Compression], §2.3, Definition 2.2.

The measures: `Survey.CompressionAmoebots.CompressionTime` (the round at which
the system is first compressed, the time of first success of
`MobilityMatters/Common/Goals.lean`) and `Survey.CompressionAmoebots.Moves` (the
total number of expansions and contractions -- the *work* -- of the particles of
an execution of the amoebot system of `MobilityMatters/Matter/LCM.lean`).  The
**epoch** measure of the asynchronous scheduler is PENDING
(`MobilityMatters/Common/Goals.lean`).

The docstring of `Goal.lean` has the table that says, for each of the axes of
the variant, which Lean component realises its value, and which components are
still **PENDING**.

## Status

| status | meaning |
|---|---|
| **PENDING model** | the obligation cannot be discharged yet: the model of its variant does not exist.  The goal and the measures of the family are formalised in `Goal.lean`; what is missing is the model (`MobilityMatters/Survey/CompressionAmoebots/Stochastic.lean`), the **Markov chain and its stationary distribution** and the **randomized engine** (`MobilityMatters/Common/Round.lean`), the **rule of the paper** (`MobilityMatters/Matter/LCM.lean`), and the **assembler of programmable matter** (`MobilityMatters/Assemble/Matter.lean`). |

**Every row below is PENDING model**: no variant of the family has a model yet,
so no obligation can be discharged here.  (This file never writes *STATED ONLY*:
the obligations of this family are not merely stated, they are not yet
stateable.)

**The next step for every row** is the same: write
`MobilityMatters/Survey/CompressionAmoebots/Stochastic.lean`, with
`model_stochastic : Formalization.Model` assembled from the components of the
variant's axis values (the table in the docstring of `Goal.lean` says which
ones), and then state the obligation there as `stmt_…`, or prove it.

## The obligations

| # | variant | obligation | kind | paper | the bounds of the survey | the goal (Lean) | status |
|---|---|---|---|---|---|---|---|
| 1 | `stochastic` | `obligation_Cannon2016Compression_stochastic_0` | `Claim` | [Cannon2016Compression] | agents -, colours -, memory -, time `\text{eventually}` | `Compresses` | PENDING model |

Row 1 is the introductory result of the paper, and the survey's own note records
that it holds "with all but exponentially small probability".  Two **preconditions**
the paper states and the model does not are recorded with the obligation rather
than with the model:

* the **bias** `λ > 2 + √2` ([Cannon2016Compression], Corollary 4.6): the number
  `2 + √2` is `Survey.CompressionAmoebots.biasThreshold` in Lean, and the
  **compression factor** the paper gives for such a bias,
  `log λ / (log λ − log (2 + √2))`, is
  `Survey.CompressionAmoebots.compressionFactor`;
* the size of the system: there is an `n∗` such that the result holds for every
  `n ≥ n∗` ([Cannon2016Compression], Theorem 4.5).

The bias `λ` is not a value of any axis of the model *programmable matter* -- it
is a parameter of the Markov chain -- and the size of the system is a
precondition of the theorem, so both belong to the obligation and not to the
model.  (`ASSUMPTIONS.md` has no entry for this family yet; the preconditions
are recorded here, in the row of the obligation they belong to, and the two
thresholds of the paper are in `Goal.lean`.)

The **other** threshold of the paper, `λ < 2.17`, is the one below which the
chain *expands* rather than compresses ([Cannon2016Compression], §5); it is
`Survey.CompressionAmoebots.expansionThreshold` in Lean.  The two thresholds do
not meet -- `expansionThreshold ≤ biasThreshold` is proved in `Goal.lean` -- so
the interval of biases `2.17 ≤ λ ≤ 2 + √2` about which the survey's open
question asks is not empty.

## The records that `Claims.lean` states as text only

The survey records two more things for this family that the generator could not
turn into a proposition: the optimality of both of the family's measures is
**unknown**, so there is nothing to state.  They are listed here so that no
record of the survey is lost; the survey's own words are in `Claims.lean`.

| # | variant | record | kind | paper | what the survey records | status |
|---|---|---|---|---|---|---|
| 2 | `stochastic` | — (no proposition in `Claims.lean`) | optimality | — | the measure `moves` is **unknown**; "—" | PENDING model |
| 3 | `stochastic` | — (no proposition in `Claims.lean`) | optimality | — | the measure `time` is **unknown**; "Mixing time not bounded" | PENDING model |

## The open question of the survey

| # | variant | record | kind | paper | what the survey records | status |
|---|---|---|---|---|---|---|
| 4 | `stochastic` | `open_stochastic_compression_amoebots_0` | open question | [Cannon2016Compression] | "Behaviour for `2.17 ≤ λ ≤ 2 + √2`, and bounds on the convergence time." | PENDING model |

The question does not name a measure the model can state, so the generator
recorded it as a proposition that is `True`; it is a question about the value of
the **bias** `λ`, which is a parameter of the Markov chain and not an axis
value, and about the **convergence time**, which the survey itself does not
bound.  The two ends of the interval it names are the two thresholds of
`Goal.lean`, and that the interval is not empty is proved there
(`expansionThreshold_le_biasThreshold`).

## The components of the variant

| assumption value | the Lean component | file |
|---|---|---|
| memory = constant | `Matter.ConstantMemoryRule` | `Matter/Amoebots.lean` |
| scheduler = sequential | `Matter.SequentialScheduler`, `Schedule.IsSequential` | `Matter/Amoebots.lean`, `Common/Schedule.lean` |
| algorithm = randomized | `Matter.RandomizedRule` | `Matter/Amoebots.lean` |
| orientation = none (the default) | `Matter.NoOrientation` | `Matter/Amoebots.lean` |
| shape = holes (the default) | `Matter.ConnectedShape` | `Matter/Amoebots.lean` |
| connectivity = connected (the default) | `Matter.StaysConnected` | `Matter/Amoebots.lean` |
| the goal of the family | `Specs.Compresses`, read as `Survey.CompressionAmoebots.Compresses` | `Specs/Matter.lean`, `Survey/CompressionAmoebots/Goal.lean` |

The **bias** of the rule is not an assumption value: it is a parameter of the
Markov chain, and it is recorded as `biasThreshold`,
`expansionThreshold` and `compressionFactor` in
`Survey/CompressionAmoebots/Goal.lean`.

## What is missing, in one place

* the **variant model**: `MobilityMatters/Survey/CompressionAmoebots/Stochastic.lean`,
  with `model_stochastic : Formalization.Model`; nothing of the family is stated
  over a model yet;
* the **Markov chain of the particles and its stationary distribution**: the goal
  of the family is a statement about the stationary distribution `π` of the
  chain, and the engine of `Common/Round.lean` has only a deterministic
  Look–Compute–Move step: PENDING, `MobilityMatters/Common/Round.lean`;
* the **randomized engine**: the coins of the particles and the probability
  semantics of the guarantees ("with probability at least `1 - ε`"): PENDING,
  `MobilityMatters/Common/Round.lean`;
* the **rule of the paper** (the bias `λ`, the acceptance probability
  `min(1, λ^(e'-e))`, the refusal of the moves that would disconnect the system
  or create a hole): PENDING, `MobilityMatters/Matter/LCM.lean`;
* the **assembler of programmable matter**, from which the model of the variant
  is built: PENDING, `MobilityMatters/Assemble/Matter.lean`;
* the **measure *epochs*** of the asynchronous scheduler ("asynchronous rounds",
  the survey's `time` measure), next to `FirstTime` and `StopTime` in
  `MobilityMatters/Common/Goals.lean`.

The measures that are in place: the round-based time measure `CompressionTime`
(`Goal.lean`, built on `FirstTime` of `Common/Goals.lean`) and the work measure
`Moves` (`Goal.lean`, on the amoebot system of `Matter/LCM.lean`).

## What is proved

Only the *goal* and its *measures*, in
`MobilityMatters/Survey/CompressionAmoebots/Goal.lean`:

* the goal of the family **is** the spec predicate `Specs.Compresses`
  (`compresses_iff_specs`), and it is "the property holds with probability at
  least `1 - ε` under `π`" (`compresses_iff_holdsWithProb`);
* the goal is **monotone** in the failure probability `ε` (`compresses_mono_eps`);
* the goal on a run of the chain: `EventuallyCompressed`, `CompressionTime`, with
  `compressionTime_spec` and `compressionTime_le`;
* the **perimeter** of the configurations of one and of two particles
  (`perimeter_singleton`, `perimeter_card_one`, `perimeter_card_two_ge`,
  `perimeter_card_two_far`, `perimeter_card_two_near`) and the **minimum**
  possible perimeter of one and of two particles (`minPerimeter_one`,
  `minPerimeter_two`);
* the **thresholds of the bias**: `biasThreshold` lies between `2` and `4`
  (`biasThreshold_bounds`), the expansion threshold does not pass it
  (`expansionThreshold_le_biasThreshold`), and the compression factor of a bias
  above the threshold is above `1` (`compressionFactor_gt_one`);
* the **inclusions** between the values of the axes the family uses:
  `scheduler_sequential_is_strong`, `scheduler_strong_is_weak`,
  `orientation_commonDirection_is_full`,
  `shape_simplyConnected_is_connected` and
  `connectivity_staysConnected_is_connectedAtEnds`;
* the **defaults**: the assumptions the survey records for the variant
  (`surveyAssumptions`, checked against the generated file by
  `surveyAssumptions_agree`), the level-`0` values of the axes the variant does
  not record (`defaultsFor`), the **standard values** of the family
  (`standardAssumptions`, checked by `standardAssumptions_agree`), and the
  **ignored axes** (none: `ignoredAxes`, `ignoredAxes_empty`);
* the **sanity lemmas**: the goal of the family is satisfiable on a trivial
  instance -- the single particle, whose configuration has the minimum possible
  perimeter (`compresses_singleParticle`) -- and it is not met by every
  distribution: two particles that are not neighbours are not compressed
  (`not_compresses_farPair`, `compresses_not_trivial`); the `moves` measure is
  `0` in the idle execution (`moves_idle`).

No result of the survey is proved for this family yet.

[Cannon2016Compression]: https://arxiv.org/abs/1603.07991

## Rows added 6 Nov 2026

| Obligation | Variant | Statement in words | Status |
|---|---|---|---|
| `obligation_Cannon2016Compression_stochastic_0` | `stochastic` | The survey records compression amoebots [Cannon2016Compression] with eventual success. | STATED ONLY — no proof found for the generated obligation. |
| `open_stochastic_compression_amoebots_0` | `stochastic` | Behaviour for $2.17 \le \lambda \le 2+\sqrt2$, and bounds on the convergence time. | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |

## Generator switch — 6 Nov 2026: the team comes from the instance

The models are now `Assemble.MatterTeam.assembleT` (`scripts/generate_models.py`, `MATTER_TEAM_FAMILIES`): an algorithm is one rule for every positive team, and the instance supplies the team (`model_<variant>_teamAt`); the number of particles is the team. The generated obligations are `ClaimT`, `NeedsOmegaTimeT`, `ThetaBoundTimeT`, `QuestionT` and `QuestionOnT` (`scripts/formalize.py`, `amoebot_team_shape`). The sources of the family ([Cannon2016Compression]) are stated for every connected configuration of `n` particles, so the team class of every row is every admitted team (`Bound.finite`). No row of the family was booked before the switch, so no proof is rebound and no row changes status; the lower bounds stay unproved (a lower bound needs a uniform solver in the same model, and none exists for this family yet). The table below is the current status of every generated row; it supersedes the `PENDING model` cells above (the generated models of every variant exist, `Models.lean`).

| obligation | generated shape | team class | status |
|---|---|---|---|
| `obligation_Cannon2016Compression_stochastic_0` | `ClaimT` | every admitted team (`Bound.finite`) | STATED ONLY |
| `open_stochastic_compression_amoebots_0` | `True` | — | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True) |

## Implementation audit — 6 November 2026

Examined, still **STATED ONLY**: `obligation_Cannon2016Compression_stochastic_0`.

The model admits arbitrary real α and fixes movement to stationary; the stochastic stationary-distribution result has no corresponding probabilistic semantics. No uniform solver for the generated claim is established.

These are model/verification findings, not new refutations or proved survey results. Existing historical sections describing models as missing predate `Models.lean`; generated models now exist. No new theorem is claimed in this audit.

## Model repair — 6 November 2026

Admission now requires α > 1 and the particle engine permits expansion and contraction. The model remains a deterministic all-runs reachability restriction, not a stationary-distribution or high-probability model; the source bias relation and probability semantics remain open. See `proof/amoebot-statement-fixes-2026-11-06.md` for statement changes requested from the generator lane.

## Audit against the source — 20-22 Nov 2026 (hub task 188)

The variant `stochastic` was compared with [Cannon2016Compression] again (contract of 20 Nov 2026, approved by the coordinator the same day; first audit: hub task 131).

| variant | record | status |
|---|---|---|
| `stochastic` | `Cannon2016Compression_0` | NOT STATED (`RESULT_NOT_STATED`, task 131; re-audited task 188): a stationary-distribution result (λ > (2+√2)^{α/(α−1)}, n > n*) of a randomised chain; the deterministic engine cannot state it. |
| `stochastic` | optimality `moves`, `time` | unknown in the survey; no declaration; faithful to §3.7 p. 24 and §6 p. 37 (no mixing-time or move bound). |
| `stochastic` | `open_stochastic_compression_amoebots_0` | text only (`True`), faithful to §6 p. 37; not counted. |

* Model sanity: `T188.S1`, `T188.S2` (the idle program meets the goal on one particle and fails on the line of three) are scratch proofs (`ownscratch/lane2/t188/Sanity.lean`), not library theorems.
* The generated model reads the deterministic `CompressionTask`, not `Compresses`; its `mechanism` and `space` axes are inert defaults; `Specs.perimeter` is the paper's `p(σ)` only without holes. All in the model docstring (`MODEL_NOTES`).
* `Goal.lean`: docstrings only (G1-G4 of the contract). Not done here, recorded by the automated review: the docstrings of `EventuallyCompressed` and `CompressionTime` still present the deterministic `∃ t` reading as the survey's "eventually", and the section "The model" still says an instance is a distribution `π`.
