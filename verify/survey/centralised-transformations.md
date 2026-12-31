# Centralised transformations: the status of the family's obligations

**Family:** `centralised-transformations` — 2 variants, 8 obligations
(`data/problems/centralised-transformations.json`; the obligations are the
`Claims.centralised_transformations.obligation_…` definitions of
`MobilityMatters/Formalization/Claims.lean`, namespace `centralised_transformations`),
plus 3 open questions of the survey and 2 records the generator states as text only.
**Goal layer:** `MobilityMatters/Survey/CentralisedTransformations/Goal.lean`
(module `MobilityMatters.Survey.CentralisedTransformations.Goal`).

**Status of this file:** the *goal* of the family, its two readings, its two
measures (`moves`, `time`) and its **defaults** are now fixed in Lean, once, with the
readings the two variants need; the *models* of the variants, and therefore every
obligation, are still missing.  **No obligation is discharged**, and none is even
*stated* over a model: the family has no concrete model yet —
`MobilityMatters/Survey/CentralisedTransformations/<Variant>.lean` is PENDING.  An
obligation can only be written down over the model of its variant, so every row
below has the status **PENDING model**; there is no other status in this file.
(The *assembler* of programmable matter, `MobilityMatters/Assemble/Matter.lean`,
now exists and builds the model of the family from the values of its axes,
`Assemble.Matter.assemble` / `Assemble.Matter.centralisedModel`; it reads the goal
of this layer -- `RunGoal` and `Instance` -- so the model of a variant is one line
away.  The variant files themselves, and with them every obligation, are still
missing.)

The goal the obligations are about is the family's own: the `n` **modules** that
occupy the **cells** of the **square grid** and form a **connected** **shape** must
be transformed into a given **target shape** with the same number of modules, by the
local moves the **mechanism** axis allows.  The spec predicate of the family is
`Specs.Transforms` (tagged `-- problem: centralised-transformations`), and the goal
of the family is that predicate; the two variants read it with the two mechanisms
(`Problems.RotationMove` and `Problems.RotationOrSlidingMove`, the values of the
`mechanism` axis, `Problems/Other.lean`).

**Statuses.**

* **PENDING model** — the obligation is recorded in `Claims.lean` over the survey's
  generic interface, and it cannot be discharged until the **model of its variant**
  exists (`MobilityMatters/Survey/CentralisedTransformations/<Variant>.lean`).
  The survey's own words are in the docstring of the obligation.

## The obligations

| # | variant | obligation (`Claims.centralised_transformations.…`) | kind | paper | the bounds of the survey | the goal (Lean) | status |
|---|---|---|---|---|---|---|---|
| 1 | `rotation` | `obligation_Michail2019Transformation_rotation_0` | `Claim` | [Michail2019Transformation] | agents -, memory -, moves `\text{decidable in P}` (the bound could not be read off automatically, so the measure is left unconstrained) | `GoalRotation` | PENDING model |
| 2 | `sliding` | `obligation_Michail2019Transformation_sliding_0` | `Claim` | [Michail2019Transformation] | agents -, memory -, time `O(n)` | `GoalSliding` | PENDING model |
| 3 | `sliding` | `obligation_Michail2019Transformation_sliding_0_moves` | `Claim` | [Michail2019Transformation] | agents -, memory -, moves `O(n^2)` | `GoalSliding` | PENDING model |
| 4 | `sliding` | `obligation_Almethen2020Pushing_sliding_1` | `Claim` | [Almethen2020Pushing] | agents -, memory -, moves `O(n\log n)` | `GoalSliding` | PENDING model |
| 5 | `sliding` | `obligation_lb_Michail2019Transformation_sliding_0` | `NeedsOmega` | [Michail2019Transformation] | moves `Ω(n^2)`; bottleneck **distance** | `GoalSliding` | PENDING model |
| 6 | `sliding` | `obligation_lb_Michail2019Transformation_sliding_1` | `NeedsOmega` | [Michail2019Transformation] | time `Ω(n)`; bottleneck **distance** | `GoalSliding` | PENDING model |
| 7 | `sliding` | `obligation_optimal_moves_sliding` | `ThetaBound` | [Michail2019Transformation] | moves **tight**: `Θ(n^2)` | `GoalSliding` | PENDING model |
| 8 | `sliding` | `obligation_optimal_time_sliding` | `ThetaBound` | [Michail2019Transformation] | time **tight**: `Θ(n)` (parallel time) | `GoalSliding` | PENDING model |

Rows 2 and 3 are the **same** result of [Michail2019Transformation] stated twice,
once for each of the two time-like measures the family records: the framework's
`Model` has a single `time` field, so the model of the variant must *choose* the
measure it carries (`moves` or the parallel `time`), and the generator states the
claim once for each choice.

The **preconditions** the survey records for the rows, which belong to the
obligation and not to the model:

| # | the precondition | the paper |
|---|---|---|
| 5 | *Theorem 18: transforming a ladder into a line*; it *holds even without preserving connectivity* | [Michail2019Transformation], Theorem 18 |
| 6 | *Proposition 15 (arXiv version)*; *connectivity is preserved* | [Michail2019Transformation], Proposition 15 |
| 4 | the **line-pushing mechanism**: *one move shifts a whole line of modules* — a mechanism the `mechanism` axis of the survey does **not** have; and *the shape may disconnect* | [Almethen2020Pushing] |
| 2, 3, 7, 8 | the two shapes are **connected** and of the same **order**, and the transformation **preserves the connectivity** | [Michail2019Transformation], §5 |

## The records that `Claims.lean` states as text only

The survey records two more things for this family that the generator could not
turn into a proposition -- the two optimality claims of the variant `rotation`,
whose values the survey records as "unknown" -- and the three **open questions**.
They are listed here so that no record of the survey is lost; the survey's own words
are in `Claims.lean`.

| # | variant | record | kind | paper | what the survey records | status |
|---|---|---|---|---|---|---|
| 9 | `rotation` | — (no proposition in `Claims.lean`) | optimality | — | the measure `moves` is **unknown** ("—") | PENDING model |
| 10 | `rotation` | — (no proposition in `Claims.lean`) | optimality | — | the measure `time` is **unknown** ("—") | PENDING model |
| 11 | `rotation` | `open_rotation_centralised_transformations_0` (an **open question**, not an obligation) | open question | [Michail2019Transformation] | "What is the complexity of connectivity-preserving transformability with rotations alone? The paper leaves it open (Section 7)" | PENDING model |
| 12 | `sliding` | `open_sliding_centralised_transformations_0` (an **open question**, not an obligation) | open question | [Almethen2020Pushing] | "Prove the suspected `Ω(n\log n)` lower bound for universal transformations with line pushing" | PENDING model |
| 13 | `sliding` | `open_sliding_centralised_transformations_1` (an **open question**, not an obligation) | open question | [Almethen2020Pushing] | "Distributed universal transformations with line pushing" | PENDING model |

## The goals of the variants

| goal variant | Lean | the reading |
|---|---|---|
| rotation (the **standard** variant) | `GoalRotation` | `Specs.Transforms Problems.RotationMove`: the shape transforms into the target shape by **rotations** alone |
| sliding | `GoalSliding` | `Specs.Transforms Problems.RotationOrSlidingMove`: the shape transforms into the target shape by **rotations and slidings** |

The goal of the family is `Goal Move S₀ F` (the specification, with the move
relation as a parameter), and the two variants instantiate it.  The two goals are
**ordered**: the mechanism of the variant `sliding` contains the one of the variant
`rotation`, so `goalRotation_imp_goalSliding` records the inclusion between the two
values of the axis `mechanism`.

The goal is *not* a temporal goal over a run: it is the statement that **a**
transformation exists.  `RunGoal` is the same statement read on a **run** of shapes,
and `ExecGoal` is that reading on an execution of the Look–Compute–Move engine of
`Common/Round.lean`.

An **instance** of the family is `Instance`: the **start shape**, the **target
shape**, both **connected** and of the same number of modules ("any two connected
shapes `A`, `B` of the same order", [Michail2019Transformation], §5).  Its goal is
`Instance.goal`, and the **trivial instance** -- the modules that already occupy the
target shape -- is `trivialInstance`.

## The measures of the family

| Lean declaration | signature | the measure |
|---|---|---|
| `Plan.moves` | `{Move} {S₀ F} → Plan Move S₀ F → ℕ` | the survey's `moves`: the number of **sequential moves** of a transformation — exactly one module moves at each step, and a move is one rotation or one sliding ([Michail2019Transformation], §2) |
| `minMoves` | `{Move} {S₀ F} → Specs.Transforms Move S₀ F → ℕ` | the **least** number of sequential moves with which `S₀` transforms into `F`: the quantity the `O(n²)` and the `Ω(n²)` bounds of the survey are about |
| `Plan.time` | `{Move} {S₀ F} → Plan Move S₀ F → (∃ t, IsTarget F (plan.shapes t)) → ℕ` | the **sequential** time: the first step at which the target shape is reached (the time of first success of `Common/Goals.lean`) |
| `ParallelPlan.time` | `{Move} {S₀ F} → ParallelPlan Move S₀ F → ℕ` | the survey's `time`: the **parallel time**, the number of steps in each of which several modules may move at once ([Michail2019Transformation], §2) |
| `minTime` | `{Move} {S₀ F} → Nonempty (ParallelPlan Move S₀ F) → ℕ` | the **least parallel time**: the quantity the `O(n)` and the `Ω(n)` bounds of the survey are about |
| `ParallelPlan.moves` | `{Move} {S₀ F} → ParallelPlan Move S₀ F → ℕ` | the number of modules that move in a parallel transformation |

## The components of the variants

| assumption value | the Lean component | file |
|---|---|---|
| mechanism = rotation | `Problems.RotationMove` | `Problems/Other.lean` |
| mechanism = sliding | `Problems.RotationOrSlidingMove` | `Problems/Other.lean` |
| the goal of the family | `Specs.Transforms`, read as `GoalRotation` / `GoalSliding` | `Specs/Matter.lean`, `Survey/CentralisedTransformations/Goal.lean` |
| orientation = none (the default of an ignored axis) | `Matter.NoOrientation` | `Matter/Amoebots.lean` |
| scheduler = weak (the default) | `Matter.WeakScheduler` | `Matter/Amoebots.lean` |
| memory = oblivious (the default) | `Matter.ObliviousRule` | `Matter/Amoebots.lean` |
| algorithm = deterministic (the default) | `Matter.DeterministicRule` | `Matter/Amoebots.lean` |
| shape = holes (the default) | `Matter.ConnectedShape` | `Matter/Amoebots.lean` |
| connectivity = connected (the default) | `Matter.StaysConnected` | `Matter/Amoebots.lean` |
| the **assembler** of the model | `Assemble.Matter.assemble`, `Assemble.Matter.centralisedModel` | `Assemble/Matter.lean` |

The family **ignores** those six axes of the model *programmable matter*
(`data/models/programmable-matter.json`): the survey's `ignore_axes` for
`centralised-transformations` is exactly that list, so their level-0 values are the
**defaults** of the family (`defaults`), and the **standard values** are the
assumptions the survey records for the standard variant `rotation` together with
those defaults (`standardAssumptions`, checked against
`Claims.centralised_transformations.assumptions_rotation` by
`variantAssumptions_agree` and `standardAssumptions_eq`).

## What is missing, in one place

* the **variant models**: `MobilityMatters/Survey/CentralisedTransformations/<Variant>.lean`,
  one per variant, each with `model_<Variant> : Formalization.Model`;
  nothing of the family is stated over a model yet.  The **assembler** of
  programmable matter (`MobilityMatters/Assemble/Matter.lean`,
  `Assemble.Matter.assemble`) already builds the model of the family from the
  values of its axes, so what is missing is the per-variant file and the proofs;
* the **Look–Compute–Move system of the modules** (the entity is a module, the
  action is a rotation or a sliding): **PENDING** `MobilityMatters/Matter/LCM.lean`.
  The model of the family does not need one -- a **centralised algorithm** plans the
  moves, so the model of a variant is a *plan* -- but the reading of the goal on an
  execution of the engine (`ExecGoal`) does;
* the **parallel step** of the paper, read as the "disjoint swept areas" of
  footnote 1 of [Michail2019Transformation] §2: the goal layer reads it as
  "distinct modules, distinct destinations, no module moves into the cell another
  module vacates, every module moves into an empty cell" (`ParallelStep`), and the
  stronger condition on the swept areas belongs to the model layer;
* the **freedom of translating and rotating the shapes**: the problem definitions of
  the paper ([Michail2019Transformation], §2.1) ask whether `A` transforms into `B`
  "usually under translations and rotations of the shapes", while the goal of the
  family is the transformation of §2 itself, of the two shapes *as they are*.  The
  freedom is a **precondition** of the results, not part of the goal.

## What is proved

Only the *goal* and its *measures*, in
`MobilityMatters/Survey/CentralisedTransformations/Goal.lean`:

* the goal of the family **is** the specification `Specs.Transforms`
  (`goal_iff_specs`), and each variant's goal is that specification with the move
  relation of its mechanism (`goalRotation_iff_specs`, `goalSliding_iff_specs`);
* the goal of the family is the existence of a run that satisfies it
  (`goal_iff_runGoal`), and it is read on an execution of the Look–Compute–Move
  engine (`ExecGoal`);
* the **inclusion between the values of the axis `mechanism`**:
  `goalRotation_imp_goalSliding`;
* the **moves** of the two mechanisms are **sound**: the module that moves leaves an
  occupied cell for an empty one, so no two modules ever share a cell
  (`SoundMove`, `rotationMove_sound`, `rotationOrSlidingMove_sound`); a **rotation
  preserves the colour** of the chessboard (`ColourPreserving`,
  `rotationMove_preserves_colour`, [Michail2019Transformation], Observation 1);
  a sequential transformation **is** a transformation (`plan_iff_transforms`) and a
  **parallel** one (`Plan.toParallel`, `parallelOf`);
* the **measures**: `Plan.moves`, the first success `Plan.time` with
  `planTime_spec` and `planTime_le`, the least number of moves `minMoves` with
  `minMoves_spec` and `minMoves_le`, the parallel time `ParallelPlan.time`, the
  least parallel time `minTime` with `minTime_spec` and `minTime_le`, and the fact
  that **parallelism does not hurt** (`minTime_le_minMoves`);
* the **sanity lemmas**: each goal is satisfiable on a trivial instance --
  the modules that already occupy the target shape (`goalRotation_satisfiable`,
  `goalSliding_satisfiable`, `instanceGoal_satisfiable`) -- and none of them is met
  by every instance: a transformation never changes the number of modules
  (`plan_single`, `goalRotation_not_trivial`, `goalSliding_not_trivial`), and with
  rotations only it never changes the colour of the chessboard of a module either
  (`rotationMove_preserves_colour`, `plan_single_colour`,
  `goalRotation_not_trivial_colour`), which is the obstruction of
  [Michail2019Transformation], Proposition 3;
* the **defaults**: the assumptions of the two variants agree with the generated
  ones (`variantAssumptions_agree`), the standard values are the ones of the
  standard variant together with the defaults (`standardAssumptions_eq`), the
  defaults mention only ignored axes (`defaults_are_ignored`), and the family
  reads the axis `mechanism`, which it does not ignore (`mechanism_not_ignored`).

All the 73 declarations of the file depend only on `propext`, `Classical.choice`
and `Quot.sound` (`#print axioms`, checked in a scratch file outside the
repository: no other axiom, no `sorry`).

No result of the survey is proved for this family yet.

[Michail2019Transformation]: https://arxiv.org/abs/1703.04381
[Almethen2020Pushing]: https://arxiv.org/abs/1904.12777

## Rows added 6 Nov 2026

| Obligation | Variant | Statement in words | Status |
|---|---|---|---|
| `obligation_Almethen2020Pushing_sliding_1` | `sliding` | The survey records centralised transformations [Almethen2020Pushing] with $O(n\log n)$ moves. | NOT STATED (hub task 178, 22 Nov 2026: `RESULT_NOT_STATED` of `scripts/formalize.py`): line pushing is not on the `mechanism` axis, and over moves of one module the row is false ([Michail2019Transformation] Thm 18); hub task 149 keeps the restatement. Earlier: no proof found for the generated obligation. |
| `obligation_Michail2019Transformation_rotation_0` | `rotation` | The survey records centralised transformations [Michail2019Transformation] with polynomial-time decidability. | NOT STATED (hub task 178, 22 Nov 2026: `RESULT_NOT_STATED` of `scripts/formalize.py`): the source's claim is the complexity of a decision problem (Thm 9 'in P', Thm 10 'in PSPACE'); a `ClaimT` row would say every instance is transformable by rotations. Earlier: no proof found for the generated obligation. |
| `obligation_Michail2019Transformation_sliding_0` | `sliding` | The survey records centralised transformations [Michail2019Transformation] with $O(n)$ time. | PROVED (`RowsSlidingParallel.obligation_Michail2019Transformation_sliding_0`) — hub task 150, accepted 25 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: our own schedule (skyline compaction, then drain into a line, and back), not the pipelined perimeter walk of the paper's Thm 19. Earlier: STATED ONLY — audit #178 (22 Nov 2026): parallel time, read over `model_sliding_parallel` (valid parallel steps, connected shape after each step) and the placed goal. Earlier: no proof found for the generated obligation. proof submitted 25 Dec 2026 (hub task 150: `RowsSlidingParallel.obligation_Michail2019Transformation_sliding_0`, MobilityMatters/Survey/CentralisedTransformations/Rows/SlidingParallel.lean; independent automated review ok; coordinator acceptance pending) |
| `obligation_Michail2019Transformation_sliding_0_moves` | `sliding` | The survey records centralised transformations [Michail2019Transformation] with $O(n^2)$ moves. | PROVED (`RowsSliding.obligation_Michail2019Transformation_sliding_0_moves`) — hub task 763, accepted 24 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — audit #178 (22 Nov 2026): read over the placed model; the sequential goal does not require connected intermediate shapes, so the row is weaker than Thm 14 on that point. Earlier: no proof found for the generated obligation. Proof submitted 24 Nov 2026 (hub task 763: `RowsSliding.obligation_Michail2019Transformation_sliding_0_moves`, MobilityMatters/Survey/CentralisedTransformations/Rows/Sliding.lean; independent automated review ok; coordinator acceptance pending) |
| `obligation_lb_Michail2019Transformation_sliding_0` | `sliding` | Survey lower bound [Michail2019Transformation] on the measure `moves`: at least \Omega(n^2). | PROVED — re-proved over the placed model (hub task 178, 22 Nov 2026: the goal is the target up to a translation and a quarter turn, `RunGoalPlaced`): `LadderLower.obligation_lb_Michail2019Transformation_sliding_0`, statement unchanged, Lemma 17 / Thm 18, `c = 32`; the earlier proof was over the goal with the exact target cells. Earlier: accepted 18 Nov 2026 on the user's instruction (hub task 111, proof submitted 16 Nov 2026; axiom audit standard only; serial root build passed). hub task 111: `LadderLower.obligation_lb_Michail2019Transformation_sliding_0`, MobilityMatters/Survey/CentralisedTransformations/LadderLower.lean; independent automated review ok (16 Nov 2026); accepted 18 Nov 2026. Ladder → line instances (Theorem 18, p. 31), `c = 8`; Lemma 17's potential replaced by the height sum over the fixed target line (|ΔΦ| ≤ 1 per rotation or sliding move, `potential_step_abs`); holds for every algorithm. Earlier: STATED ONLY — no proof found for the generated obligation. |
| `obligation_lb_Michail2019Transformation_sliding_1` | `sliding` | Survey lower bound [Michail2019Transformation] on the measure `time`: at least \Omega(n). | PROVED (`RowsSlidingParallel.obligation_lb_Michail2019Transformation_sliding_1`) — hub task 150, accepted 25 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: proved on the ladder-to-line family (n <= 4 parTime + 4); the pair of shapes at distance 2 of Prop. 15 (p. 34) is NOT FORMALISED. Earlier: STATED ONLY — audit #178 (22 Nov 2026): read over the placed model; a proof needs the shapes of Prop. 15. Earlier: no proof found for the generated obligation. proof submitted 25 Dec 2026 (hub task 150: `RowsSlidingParallel.obligation_lb_Michail2019Transformation_sliding_1`, MobilityMatters/Survey/CentralisedTransformations/Rows/SlidingParallel.lean; independent automated review ok; coordinator acceptance pending) |
| `obligation_optimal_moves_sliding` | `sliding` | the measure `moves` of the variant "Rotation and sliding" is tight. $\Theta(n^2)$ moves. | PROVED (`RowsSliding.obligation_optimal_moves_sliding`) — hub task 763, accepted 24 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — audit #178 (22 Nov 2026): lower half PROVED (`LadderLower`), upper half unproved; read over the placed model, connectivity of intermediate shapes not required. Earlier: no proof found for the generated obligation. Proof submitted 24 Nov 2026 (hub task 763: `RowsSliding.obligation_optimal_moves_sliding`, MobilityMatters/Survey/CentralisedTransformations/Rows/Sliding.lean; independent automated review ok; coordinator acceptance pending) |
| `obligation_optimal_time_sliding` | `sliding` | the measure `time` of the variant "Rotation and sliding" is tight. $\Theta(n)$ parallel time. | PROVED (`RowsSlidingParallel.obligation_optimal_time_sliding`) — hub task 150, accepted 25 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — audit #178 (22 Nov 2026): read over `model_sliding_parallel` and the placed goal; both halves unproved. Earlier: no proof found for the generated obligation. proof submitted 25 Dec 2026 (hub task 150: `RowsSlidingParallel.obligation_optimal_time_sliding`, MobilityMatters/Survey/CentralisedTransformations/Rows/SlidingParallel.lean; independent automated review ok; coordinator acceptance pending) |
| `open_rotation_centralised_transformations_0` | `rotation` | What is the complexity of connectivity-preserving transformability with rotations alone? The paper leaves it open (Section 7) [Michail2019Transformation]. | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |
| `open_sliding_centralised_transformations_0` | `sliding` | Prove the suspected $\Omega(n\log n)$ lower bound for universal transformations with line pushing [Almethen2020Pushing]. | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |
| `open_sliding_centralised_transformations_1` | `sliding` | Distributed universal transformations with line pushing [Almethen2020Pushing]. | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |

## Generator switch — 6 Nov 2026: the team comes from the instance

The models are now `Assemble.MatterTeam.assembleT` (`scripts/generate_models.py`, `MATTER_TEAM_FAMILIES`): an algorithm is one rule for every positive team, and the instance supplies the team (`model_<variant>_teamAt`) -- for this family the central plan is already uniform, and the team is the number of modules of the start (`centralisedModelT`, `teamAt = start.ncard`; the legacy `agents` stays the one controller). The generated obligations are `ClaimT`, `NeedsOmegaTimeT`, `ThetaBoundTimeT`, `QuestionT` and `QuestionOnT` (`scripts/formalize.py`, `amoebot_team_shape`). The sources of the family ([Michail2019Transformation], [Almethen2020Pushing]) are stated for every connected configuration of `n` particles, so the team class of every row is every admitted team (`Bound.finite`). No row of the family was booked before the switch, so no proof is rebound and no row changes status; the lower bounds stay unproved (a lower bound needs a uniform solver in the same model, and none exists for this family yet). The table below is the current status of every generated row; it supersedes the `PENDING model` cells above (the generated models of every variant exist, `Models.lean`).

| obligation | generated shape | team class | status |
|---|---|---|---|
| `obligation_Michail2019Transformation_rotation_0` | `ClaimT` | every admitted team (`Bound.finite`) | STATED ONLY |
| `open_rotation_centralised_transformations_0` | `True` | — | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True) |
| `obligation_Michail2019Transformation_sliding_0` | `ClaimT` | every admitted team (`Bound.finite`) | PROVED (`RowsSlidingParallel.obligation_Michail2019Transformation_sliding_0`) — hub task 150, accepted 25 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: our own schedule (skyline compaction, then drain into a line, and back), not the pipelined perimeter walk of the paper's Thm 19. Earlier: STATED ONLY |
| `obligation_Michail2019Transformation_sliding_0_moves` | `ClaimT` | every admitted team (`Bound.finite`) | PROVED (`RowsSliding.obligation_Michail2019Transformation_sliding_0_moves`) — hub task 763, accepted 24 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY |
| `obligation_Almethen2020Pushing_sliding_1` | `ClaimT` | every admitted team (`Bound.finite`) | STATED ONLY |
| `obligation_lb_Michail2019Transformation_sliding_0` | `NeedsOmegaTimeT` | every admitted team (`Bound.finite`) | PROVED — accepted 18 Nov 2026 on the user's instruction (hub task 111, proof submitted 16 Nov 2026; axiom audit standard only; serial root build passed). hub task 111: `LadderLower.obligation_lb_Michail2019Transformation_sliding_0`, MobilityMatters/Survey/CentralisedTransformations/LadderLower.lean; independent automated review ok (16 Nov 2026); accepted 18 Nov 2026. Ladder → line instances (Theorem 18, p. 31), `c = 8`; Lemma 17's potential replaced by the height sum over the fixed target line (|ΔΦ| ≤ 1 per rotation or sliding move, `potential_step_abs`); holds for every algorithm. Earlier: STATED ONLY |
| `obligation_lb_Michail2019Transformation_sliding_1` | `NeedsOmegaTimeT` | every admitted team (`Bound.finite`) | PROVED (`RowsSlidingParallel.obligation_lb_Michail2019Transformation_sliding_1`) — hub task 150, accepted 25 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: proved on the ladder-to-line family (n <= 4 parTime + 4); the pair of shapes at distance 2 of Prop. 15 (p. 34) is NOT FORMALISED. Earlier: STATED ONLY |
| `obligation_optimal_moves_sliding` | `ThetaBoundTimeT` | every admitted team (`Bound.finite`) | PROVED (`RowsSliding.obligation_optimal_moves_sliding`) — hub task 763, accepted 24 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY |
| `obligation_optimal_time_sliding` | `ThetaBoundTimeT` | every admitted team (`Bound.finite`) | PROVED (`RowsSlidingParallel.obligation_optimal_time_sliding`) — hub task 150, accepted 25 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY |
| `open_sliding_centralised_transformations_0` | `True` | — | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True) |
| `open_sliding_centralised_transformations_1` | `True` | — | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True) |

## Implementation audit — 6 November 2026

Examined, still **STATED ONLY**: `obligation_Almethen2020Pushing_sliding_1`, `obligation_Michail2019Transformation_rotation_0` (`obligation_lb_Michail2019Transformation_sliding_0` is PROVED, hub task 111, accepted 18 Nov 2026; the other sliding rows of [Michail2019Transformation] are PROVED by hub tasks 763 and 150).

CentralPlan contains one fixed shapes sequence, while every instance is admitted and RunGoal requires shapes 0 = start. Two admissible instances with different starts cannot both be solved by one such plan: the algorithm must instead compute a plan from its instance. This is a model finding, not a survey impossibility. Rotation decidability is also generated as universal transformation, and moves and parallel time share one sequential-move measure; line pushing has no matching mechanism. Consequently no upper, lower or tight row is booked.

These are model/verification findings, not new refutations or proved survey results. Existing historical sections describing models as missing predate `Models.lean`; generated models now exist. No new theorem is claimed in this audit.

## Model repair — 6 November 2026

The team model now selects a plan as a function of the instance; this is an unrestricted mathematical function and planning time and computability are not modelled. Decidability, line pushing and parallel time still need the statement/model changes in the generator-lane report. See `proof/amoebot-statement-fixes-2026-11-06.md` for statement changes requested from the generator lane.

## Audit #178 (22 Nov 2026)

Audit #178 (rotation, sliding; [Michail2019Transformation], [Almethen2020Pushing]; contract approved 20 Nov
2026). The goal of the generated models is now the target up to a translation and a quarter turn (`Placed`,
`RunGoalPlaced`; the source's "possibly after rotations and translations"), and `Instance` asks a finite
start shape. The `Ω(n²)` moves row is re-proved over this goal (`LadderLower`, `c = 32`), with the sanity
facts `solves_oneCell` and `not_solves_idle_ladder`. Two rows are NOT STATED: the rotation result (a
decision-complexity claim) and the [Almethen2020Pushing] row (line pushing is not on the `mechanism` axis).
The sequential goal does not require connected intermediate shapes, so the upper rows are weaker than Thm 14
on that point; the lower rows are at full strength. `space` is labelled `2d` (not read by the family). The
first table of this file still shows 'PENDING model' for rows whose models exist.
