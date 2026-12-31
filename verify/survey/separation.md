# Separation: the status of the family's obligations

The survey's family `separation` (mobile robots in the plane) has **2 variants**
and the obligations the survey records for them.  The obligations themselves are
in `MobilityMatters/Formalization/Claims.lean`, namespace `Claims.separation`
(generated from `../MobilityMatters/data/problems/separation.json` by
`scripts/formalize.py`).

The **goal** of the family, its two readings, its two measures (`time`,
`colours`) and its **defaults** are formalised in
`MobilityMatters/Survey/Separation/Goal.lean`:

| goal variant | Lean | variants that use it |
|---|---|---|
| separation into **parallel lines** | `Survey.Separation.GoalAsync` | `async` (**standard**) |
| separation into **concentric semicircles** | `Survey.Separation.GoalOpaque` | `opaque` |

Both are the survey's own specification, `MobilityMatters.Specs.Separates`
(tagged `-- problem: separation`), read with the shapes of the variant:
`GoalAsync` is `Specs.Separates col (ParallelLines a) c` for some direction `a`,
and `GoalOpaque` is `Specs.Separates col (ConcentricSemicircles o) c` for some
centre `o`; the shared part is `Survey.Separation.Separated`, which also asks
that the robots *stay* separated ([Pyati2026Separation], Definition 1).

The measures: `Survey.Separation.SeparationTime` (the round at which the colour
classes are first separated, the time of first success of
`MobilityMatters/Common/Goals.lean`) and `Survey.Separation.Colours` (the number
of colour classes; the colours are *given*, not chosen).  The **epoch** measure
of the asynchronous scheduler is PENDING (`MobilityMatters/Common/Goals.lean`).

The docstring of `Goal.lean` has the table that says, for each of the two
variants, which Lean component realises each of its assumptions.

## Status

| status | meaning |
|---|---|
| **PENDING model** | the obligation cannot be discharged yet: the model of its variant does not exist.  The goal and the measures of the family are formalised in `Goal.lean`; what is missing is the model (`MobilityMatters/Survey/Separation/<Variant>.lean`), the coloured Look–Compute–Move system of the plane (`MobilityMatters/Plane/LCM.lean`), and, for the asynchronous variant, the epoch measure of the asynchronous scheduler (`MobilityMatters/Common/Goals.lean`). |

**The next step for every row** is the same: write
`MobilityMatters/Survey/Separation/<variant>.lean`, with
`model_<variant> : Formalization.Model` assembled from the components of the
variant's axis values (the table in the docstring of `Goal.lean` says which
ones), and then state the obligation there as `stmt_…`, or prove it.

## The obligations

| # | variant | obligation | kind | paper | the bounds of the survey | the goal (Lean) | status |
|---|---|---|---|---|---|---|---|
| 1 | `async` | `obligation_Seike2023Separation_async_0` | `Claim` | [Seike2023Separation] | colours 0; time `\text{finite}` | `GoalAsync` | NOT STATED — 23 Nov 2026 (audit #314, `RESULT_NOT_STATED`): SSYNC/chirality/circles per Flocchini p.184, Pyati p.2; source unread. Earlier: PENDING model |
| 2 | `async` | `obligation_Flocchini2025Separation_async_1` | `Claim` | [Flocchini2025Separation] | colours 0; time `\text{finite}` | `GoalAsync` | STATED ONLY (bound 24 Dec 2026 to the hand-written `model_async`, hub task 6839; the proof tasks are filed) |
| 3 | `opaque` | `obligation_Pyati2026Separation_v_opaque_0` | `Claim` | [Pyati2026Separation] | colours 0; time `O(n)` | `GoalOpaque` | STATED ONLY (bound 24 Dec 2026 to the hand-written `model_v_opaque`, hub task 6840; the proof tasks are filed) |

Row 1 carries a **precondition** that the survey records and the model cannot:
[Seike2023Separation] is stated in the **synchronous** setting
(`Schedule.AgentSync`), while the variant `async` is asynchronous.  The
precondition belongs to the obligation, not to the model (`ASSUMPTIONS.md`
records it for this family).

## The records that `Claims.lean` states as text only

The survey records five more things for this family that the generator could not
turn into a proposition: the lower bound is under a precondition the model
cannot state (it restricts the claim to a sub-case), and the four optimality
claims record no exact value.  They are listed here so that no record of the
survey is lost; the survey's own words are in `Claims.lean`.

| # | variant | record | kind | paper | what the survey records | status |
|---|---|---|---|---|---|---|
| 4 | `async` | — (no proposition in `Claims.lean`) | lower bound | [Flocchini2025Separation] | the measure `time` is at least `\text{impossible}`; bottleneck: **symmetry**; the precondition: *if some robot is uniquely coloured* | PENDING model |
| 5 | `async` | — (no proposition in `Claims.lean`) | optimality | — | the measure `colours` is **tight**; "The colours are given, not chosen." | PENDING model |
| 6 | `async` | — (no proposition in `Claims.lean`) | optimality | — | the measure `time` is **unknown** | PENDING model |
| 7 | `opaque` | — (no proposition in `Claims.lean`) | optimality | — | the measure `colours` is **tight** | PENDING model |
| 8 | `opaque` | — (no proposition in `Claims.lean`) | optimality | — | the measure `time` is **unknown**; "No lower bound recorded." | PENDING model |

The precondition of row 4 is the one the papers state and the model's interface
cannot: the impossibility of [Flocchini2025Separation] concerns the case in
which *some robot is the only one of its colour*, which restricts the claim to a
sub-case of the family.  It is recorded here as a precondition, as `DESIGN.md`
asks, and it is a precondition of the *obligation*, not part of the model.

## The components of the variants

| assumption value | the Lean component | file |
|---|---|---|
| body = point | `Plane.PointConfig` | `Plane/Robots.lean` |
| visibility = unlimited | `Plane.SeesUnlimited` | `Plane/Robots.lean` |
| opacity = transparent | `Plane.SeesTransparent` | `Plane/Robots.lean` |
| opacity = opaque | `Plane.SeesOpaque` | `Plane/Robots.lean` |
| faults = none | `Plane.PlaneNoFaults` | `Plane/Robots.lean` |
| frames = one-axis | `Plane.OneAxis` | `Plane/Robots.lean` |
| scheduler = async | `Schedule.IsAsync` | `Common/Schedule.lean` |
| scheduler = ssync | `Schedule.IsSSync` | `Common/Schedule.lean` |
| memory = fcom (the *unconscious* condition, fixed by the family's statement) | `Plane.FCOM`, `Survey.Separation.Unconscious` | `Plane/Robots.lean`, `Survey/Separation/Goal.lean` |
| movement = non-rigid (the default) | `Plane.NonRigidMove` (δ) | `Plane/Robots.lean` |
| multiplicity = none (the default) | `Common.Multiplicity.none` | `Common/Multiplicity.lean` |
| algorithm = deterministic (the default) | `Plane.DeterministicCompute` | `Plane/Robots.lean` |
| ids = anonymous (the default) | `Plane.AnonymousRobots` | `Plane/Robots.lean` |
| the goal of the family | `Specs.Separates`, read as `GoalAsync` / `GoalOpaque` | `Specs/Plane.lean`, `Survey/Separation/Goal.lean` |

## What is missing, in one place

* the **variant models**: `MobilityMatters/Survey/Separation/<variant>.lean`, one
  per variant, each with `model_<variant> : Formalization.Model`; nothing of the
  family is stated over a model yet;
* the **coloured Look–Compute–Move system of the plane**
  (`MobilityMatters/Plane/LCM.lean`): the light of a robot is its colour, the
  colours are *per robot* and *fixed*, and the robot does not see its own.  The
  system of the plane, `Plane.planeSystem`, has `Light := Unit` and the engine
  gives all the robots the same initial light (`Common.Algorithm.initLight`), so
  the coloured system does not exist yet;
* the **relation between the rounds of the engine and the epochs** of the
  asynchronous schedule, which `Common/Round.lean` leaves to the domain layers
  (`MobilityMatters/Plane/LCM.lean`);
* the **measure *epochs*** of the asynchronous scheduler
  (`MobilityMatters/Common/Goals.lean`), next to `FirstTime` and `StopTime`;
* the **assembler** of the plane (`MobilityMatters/Assemble/Plane.lean`).

The measures that are in place: the round-based time measure `SeparationTime`
(`Goal.lean`, built on `FirstTime` of `Common/Goals.lean`) and the colours
measure `Colours` (the cardinality of the light type `Fin m`, the general measure
`Common.Memory.colours`).

## What is proved

Only the *goal* and its *measures*, in `MobilityMatters/Survey/Separation/Goal.lean`:

* the goal of each variant is the spec predicate of the family, reused and read
  with the shapes of the variant (`separates_iff_exists_separatedAt`,
  `separated_imp_separates`), and the separation of a run is eventually constant
  (`separated_eventuallyConstant`);
* the regions are what they are meant to be: parallel lines with different
  offsets are disjoint (`parallelLines_disjoint`), concentric semicircles with
  different radii are disjoint (`concentricSemicircles_disjoint`), and two
  colour classes are disjoint (`colourClass_disjoint`);
* the **sanity lemmas**: each goal is satisfiable on a trivial instance
  (`goalAsync_twoLines`, `goalOpaque_twoArcs`) and none of them is met by every
  run (`not_goalAsync_together`, `not_goalOpaque_together`, `goalAsync_not_trivial`,
  `goalOpaque_not_trivial`);
* the **measures**: `separationTime_spec`, `separationTime_min`, `colours_eq`;
* the **unconscious** condition of the family is the plane's external light
  (`unconscious_of_fcom`);
* the **defaults**: the assumptions of each variant agree with the generated
  ones (`asyncAssumptions_agrees_with_claims`,
  `opaqueAssumptions_agrees_with_claims`), and every axis of the model has a
  value in them (`asyncAssumptions_has_every_axis`,
  `opaqueAssumptions_has_every_axis`).

No result of the survey is proved for this family yet.

[Seike2023Separation]: https://doi.org/10.1007/978-3-031-44274-2_24
[Flocchini2025Separation]: https://doi.org/10.1109/CANDARW64572.2024.00037
[Pyati2026Separation]: https://doi.org/10.1007/978-3-032-16632-6_5

## Rows added 6 Nov 2026

| Obligation | Variant | Statement in words | Status |
|---|---|---|---|
| `obligation_Flocchini2025Separation_async_1` | `async` | The survey records separation [Flocchini2025Separation] with 0 colours, finite time. | STATED ONLY (bound 24 Dec 2026 to the hand-written `model_async`, hub task 6839; the proof tasks are filed) |
| `obligation_Pyati2026Separation_v_opaque_0` | `v-opaque` | The survey records separation [Pyati2026Separation] with 0 colours, $O(n)$ time. | STATED ONLY (bound 24 Dec 2026 to the hand-written `model_v_opaque`, hub task 6840; the proof tasks are filed) |
| `obligation_Seike2023Separation_async_0` | `async` | The survey records separation [Seike2023Separation] with 0 colours, finite time. | NOT STATED — 23 Nov 2026 (audit #314, `RESULT_NOT_STATED`): SSYNC/chirality/circles per Flocchini p.184, Pyati p.2; source unread. Earlier: STATED ONLY — no proof found for the generated obligation. |

### Read on the admitted instances (defect queue item 30) — 12 Nov 2026

The generator now emits these rows as `ClaimT` with the same four bounds (`scripts/formalize.py`, `CLAIM_ADMITTED_FAMILIES`): a `Claim` read its memory and time bounds, and any agent or colour bound that reads the instance, on **every** world of the model, the non-admitted ones included.  The proofs of the rows booked PROVED carry over unchanged by `Claim.claimT_of_admitted` (`Formalization/TeamFromInstance.lean`; on the admitted instances the team of the run is the algorithm's and the colours do not depend on the instance); no booking changed.  Rows: `obligation_Pyati2026Separation_v_opaque_0`.


## Audit against the sources — 23 Nov 2026 (hub task 314)

async: no generated model yet (D0, generator task). Seike2023: NOT STATED (SSYNC/chirality/circles per Flocchini p.184, Pyati p.2; source unread). Flocchini2025 upper: faithful, preconditions distinct start + no uniquely coloured robot (model task). Lower bound 'uniquely coloured ⇒ impossible': not in the source (false at n=1), data correction. opaque: Pyati2026 O(n) EPOCHS (epoch measure PENDING), rigid moves (data correction), goal = semicircles of radii idx(j)·rad, either side (GoalOpaque, fixed #314); collision-freedom NOT FORMALISED. Goal: separation evaluated at the stationarity round (Separated, fixed #314).
