# Mutual visibility: the obligations of the family

**11 November 2026 (plane ASYNC runs are event runs; user decision, clean start).** The runs
of the `async` scheduler of the plane assembler (`Assemble/Plane.lean`) are now the **event
runs** of `Assemble/PlaneEventModel.lean`: separate *Look*, *Compute* (with the start of the
*Move*), progress and end-of-*Move* events, so that a robot may move on a **stale** snapshot and
is seen while it moves; every robot starts waiting; the adversary chooses the interleaving, the
frames at every *Look* and the stopping points; fairness is that every correct robot completes
infinitely many cycles; the goal is read at every event time and the epochs are those of the
event run (`PlaneAxes.EventAsync`, `PlaneEventSolves`, `PlaneEventTimeBound`). FSYNC, SSYNC and
the sequential scheduler are unchanged, and so are the generator and the obligation names.
Lower bounds witnessed by fair round runs transfer (`Assemble.Plane.assemble_solves_holds_round`:
a round run is an event run, and the goals are closed under reading the run at the times `3kt`).
The qualifier "(SSYNC SEMANTICS)" no longer applies to any plane row: a row proved over the event
runs is a real ASYNC result, and a row whose proof was a round proof is back to STATED ONLY, the
old theorem kept under a `…_ssync` name for the **atomic-round reading** of ASYNC
(`PlaneAxes.atomic`, the semantics before this date). Record: `proof/plane-async-migration.md`.
Open sub-decisions, recorded as notes (no status depends on them): (1) **`δ` known** — the
generated non-rigid models fix `δ = 1` and programs never read it, while some sources (Flocchini
et al. 2016, Algorithm 3) need `δ` known under non-rigid ASYNC; (2) **crash faults** — the event
model reads a crash as a robot with no event after its crash time (correct robots fair);
Byzantine ASYNC robots are not modelled (no generated variant has them).

No status change: every ASYNC row of the family was STATED ONLY. The exact-two lemmas of
`TeamTwo.lean` and `Proofs.lean` that run the idle program hold under the event semantics
(`Proofs.idle_two_solves_faultFree` has an event case); they are still not booked.

The family `mutual-visibility` of the survey: **12 variants**, and the obligations
that the survey records for them.  The goal of the family, the three point-robot
readings of it and the fat-robot reading, the measures of the family (time,
colours) and the defaults of the family are in
`MobilityMatters/Survey/MutualVisibility/Goal.lean`; this file is the status of
the obligations of `MobilityMatters/Formalization/Claims.lean`, namespace
`Claims.mutual_visibility`.

**Status line (6 Nov 2026).**  The family has **50 generated obligations**
(`Claims.mutual_visibility`, 12 variants: 38 results, lower bounds and optimality rows,
and 12 open questions) and a generated model for every variant
(`MobilityMatters/Survey/MutualVisibility/Models.lean`).  **Since 6 Nov 2026 the models are
`Plane.assembleT`** (the generator switch, family 6; `TEAM_SHAPES_ENABLED` and
`mutual_visibility_team_shape` of `scripts/formalize.py`): the team belongs to the instance and
**one program** covers the team class (`model_*_teamAt`), so R4 below is met.  The obligations
are `ClaimT`, `QuestionOnT` and `ColourComplexityIsT` on the team classes of their sources:

* **every team** (`Bound.finite`) for the sources stated for every `n` or `N ≥ 1`
  ([DiLuna2017Mutual], [Sharma2015Optimal], [Sharma2017Logarithmic] Th. 1.1,
  [Sharma2021Constant] Th. 1, [Sharma2018Fat] Th. 1.1, [Alsaedi2022Fat], [Bhagat2019Visibility]
  Th. 1, [Sharma2016Complete] (not read)), and for the one-colour lower bounds of
  [DiLuna2017Mutual] §7, whose "`n` unknown" is exactly the uniform reading;
* **`n ≥ 3`** for [Poudel2021FaultTolerant] (rows 25, 40; Th. 1.1 and 4.10), [Bhagat2024Fat]
  (row 31; Th. 1), [Shukla2026BudgetConstrained] (row 44; §2) and [Aljohani2018Faults] (row 38;
  Th. 1.1).  **Source disagreement**: the survey's record of row 38 carries no team
  precondition, while the paper states its theorem for `N ≥ 3`; the paper's class is used;
* **`n ≥ 4`** for [Vaidyanathan2015Log] (row 29; Th. 11, also as cited by
  [Bhagat2019Visibility]);
* the **exact team three** for the Byzantine impossibility (rows 48–50).

The team classes formalise only the sources' team preconditions; their other assumptions (the
common reference point and the budget of [Shukla2026BudgetConstrained], the known radius of
[Bhagat2024Fat], …) are not.  The ASYNC rows run with SSYNC execution semantics.

**Counts for exact generated obligations: PROVED 3 (rows 48–50), PARTIAL 8 (team-two restrictions of rows 1, 6, 7, 10, 14, 15, 23, 24), VACUOUS 0, NEGATION
PROVED 0, otherwise STATED ONLY 39** (35 obligations + 12 open-question placeholders `True`).  No status
changed.  Rows 48–50 are rebound to the uniform statement (`QuestionOnT` on `Bound.exact 3`) and
stay PROVED by the same engine run.  What changed in the stated rows: the **refutations from the
fixed-team shape** of 13 rows (3, 4, 8, 9, 11, 12, 18, 19, 20, 26, 27, 36, 37; counted 14 before) and the **8
DEGENERATE (TEAM 2) witnesses** (rows 1, 6, 7, 10, 14, 15, 23, 24) are withdrawn -- they relied
on the algorithm knowing its team and do not apply to the uniform rows; and three **statement
defects are fixed** by the generator (rows 11 and 45: the per-instance `Needs` becomes the
uniform `QuestionOnT`; row 19: the constant time lower bound reads the time).  Row 5 keeps its
defect.

What the Lean of this family does prove (none of it is a row):

* the **goal** of the family, its readings and its measures (`Survey/MutualVisibility/Goal.lean`,
  section "What the goal file proves" below);
* **reductions** over an arbitrary `Model` (`Survey/MutualVisibility/Readiness.lean`): the
  five colour-optimality rows follow from their result row and their lower-bound row as soon
  as every algorithm admits an instance; the time-optimality row of `lights-async-time` is
  the conjunction of two rows; the core of the Byzantine impossibility (a third robot kept at
  the midpoint of the other two prevents mutual visibility in every round);
* **diagnoses** of the shapes (`Survey/MutualVisibility/PlaneTimeDiagnosis.lean`, over
  `assemble axes goal` for *every* axes and goal): the time of the assembled plane model was
  **not measured** (every finite-time claim was an `O(f)`-time claim for every `f`) —
  **repaired 5 Nov 2026** (R5 below; the file now proves `time_not_free` and
  `time_measured`) — and the `Ω(1)` time row is **false** in every assembled model that has a
  solver (fixed team);
* over the **generated models** (`Survey/MutualVisibility/Proofs.lean`): the Byzantine
  impossibility (rows 48–50, PROVED on the exact team three, with non-vacuity witnesses), and,
  about the former fixed-team assembler only, `idle_two_solves_faultFree` (in every fault-free
  fixed-team model of the family the idle program of two robots with one colour solves every
  admitted instance of its team);
* library-model results outside the framework: `Variants/MutualVisibility/Lights.lean`
  (the indistinguishability half of the 1-colour impossibility, CONDITIONAL there) and
  `Theorems/MutualVisibilityShrink.lean` (*Shrink* of [DiLuna2017Mutual] collides under
  non-rigid SSYNC; a counterexample about one algorithm, not a row).

* `PROVED` — the obligation is proved over the generated model of its variant
  (`Survey/MutualVisibility/Models.lean`), in `Survey/MutualVisibility/Proofs.lean`, with
  the non-vacuity witnesses named in the row.
* Team-two cases (rows 1, 6, 7, 10, 14, 15, 23, 24) are trivial — two robots at distinct points already see each other (the idle program, `TeamTwo.lean`) — so they are recorded but not booked as sub-family results (6 Nov 2026).
* `STATED ONLY` — the obligation is stated over the generated (uniform) model and not
  discharged.  The qualifier says whether the generated statement is faithful, its team class,
  and what is ready for it.

## The goal of the family, once

The family has **no** goal axis: the nine variants ask for the same thing -- the
robots must reach, without two of them ever colliding, a configuration in which
every robot sees every other one (that is, in which **no three robots are
collinear**), because the robots are **opaque**: a robot hides the robots that
are behind it on the same line of sight.  The literature reads that thing in
three ways, and the two `fat` variants read it in a fourth one;
`MobilityMatters/Survey/MutualVisibility/Goal.lean` gives one Lean definition for
each.

| reading | the Lean definition | where it is used |
|---|---|---|
| the robots reach a configuration in which every robot sees every other one, and they never collide | `Survey.MutualVisibility.Goal` (the spec predicate `Specs.ReachesMutualVisibility`) | every variant: it is the core requirement |
| the same, and the robots **stop** there for good | `Survey.MutualVisibility.GoalTerminating` | the point-robot variants of [DiLuna2017Mutual], whose task includes the termination ("the robots ... have to reach a configuration in which they all see each other, and then terminate the execution", §7) |
| from some round on every robot sees every other one, for good; the robots need not stop | `Survey.MutualVisibility.GoalPermanent` | the weaker reading of [DiLuna2017Mutual], §1.2 ("the robots get to permanently see each other, but they never stop moving") |
| the **discs** of the fat robots never overlap, and every robot sees every other one | `Survey.MutualVisibility.GoalFat` (the visibility `Survey.MutualVisibility.SeesFat`) | the two `fat` variants, whose opacity is "some segment from `r` to `s` meets no other disc" |

`Goal` is the specification of the shared layer, reused rather than restated;
the readings are ordered (`GoalTerminating` implies `GoalPermanent`, which
implies `Goal`, and the fat reading `GoalFat` implies `Goal` as well), the
permanent reading is the temporal goal "from some round on, every robot sees
every other one" of `Common.Goals.EventuallyForever`, and the goal of the family
is the goal "no three robots are collinear" (`Specs.seesOpaque_all_iff`).  The
goal is read on the configurations of the Look–Compute–Move engine as
`ExecGoal`.

## The measures

| measure | the Lean definition | where it is defined |
|---|---|---|
| time (rounds until every robot sees every other one) | `Survey.MutualVisibility.VisibilityTime` | `Survey/MutualVisibility/Goal.lean` |
| time in **epochs** (the asynchronous variants) | `Survey.MutualVisibility.EpochTime`, `Survey.MutualVisibility.EpochIndex` | `Survey/MutualVisibility/Goal.lean` (the epoch measure itself is PENDING in `Common/Goals.lean`) |
| colours (colours of the light per robot, `0` for oblivious robots) | `Survey.MutualVisibility.Colours`, which reads the light model of the plane and the general measure `MobilityMatters.Common.colours` | `Survey/MutualVisibility/Goal.lean`, `Common/Memory.lean` |

## The defaults and the ignored axes

The survey marks **no** variant of the family `mutual-visibility` as the standard
one (`data/problems/mutual-visibility.json` has no `"standard": true`), so the
family has no standard variant.  What the variants share is the **default
assumptions** (`Survey.MutualVisibility.defaultAssumptions`): the **level-0**
value of every axis of the model `mobile-robots-in-the-plane`, namely
`body = fat`, `scheduler = async`, `memory = oblivious`, `frames = none`,
`movement = non-rigid`, `multiplicity = none`, `visibility = limited`,
`opacity = opaque`, `faults = byzantine`, `algorithm = deterministic`,
`ids = anonymous`.  An axis that a variant does not record takes that value.

The family **fixes** four axes itself, and no variant of the family records them
(`Survey.MutualVisibility.fixedAssumptions`): the robots are **opaque** (the
survey's statement), **anonymous** and **deterministic**, and they have **no
multiplicity detection** (`Survey.MutualVisibility.fixed_axes_are_not_recorded`).
Every variant of the family records `memory = lights` and
`visibility = unlimited` (`Survey.MutualVisibility.every_variant_has_lights_and_unlimited_visibility`).

The **ignored axes** of the family are the survey's `ignore_axes` for
`data/problems/mutual-visibility.json`: the list is **empty**
(`Survey.MutualVisibility.ignoredAxes`), the family records every axis of the
model in at least one variant.

## The components of the variants

| assumption value | the Lean component | file |
|---|---|---|
| body = point | `Plane.PointConfig` | `Plane/Robots.lean` |
| body = fat | `Plane.FatConfig` | `Plane/Robots.lean` |
| visibility = unlimited | `Plane.SeesUnlimited` | `Plane/Robots.lean` |
| opacity = opaque (point robots) | `Plane.SeesOpaque` | `Plane/Robots.lean` |
| opacity = opaque (fat robots) | `Survey.MutualVisibility.SeesFat` | PENDING in `Plane/Robots.lean` |
| faults = none | `Plane.PlaneNoFaults` | `Plane/Robots.lean` |
| faults = crash | `Plane.PlaneCrash` (f) | `Plane/Robots.lean` |
| faults = byzantine | `Plane.PlaneByzantine` (f) | `Plane/Robots.lean` |
| memory = lights | `Plane.LUMI` | `Plane/Robots.lean` |
| scheduler = ssync | `Schedule.IsSSync` | `Common/Schedule.lean` |
| scheduler = fsync | `Schedule.IsFSync` | `Common/Schedule.lean` |
| scheduler = async | `Schedule.IsAsync` | `Common/Schedule.lean` |
| movement = rigid | `Plane.RigidMove` | `Plane/Robots.lean` |
| movement = non-rigid | `Plane.NonRigidMove` (δ) | `Plane/Robots.lean` |
| frames = none | `Plane.NoAgreement` | `Plane/Robots.lean` |
| frames = chirality | `Plane.CommonChirality` | `Plane/Robots.lean` |
| frames = one-axis | `Plane.OneAxis` | `Plane/Robots.lean` |
| frames = compass | `Plane.Compass` | `Plane/Robots.lean` |
| multiplicity = none | `Common.Multiplicity.none` | `Common/Multiplicity.lean` |
| algorithm = deterministic | `Plane.DeterministicCompute` | `Plane/Robots.lean` |
| ids = anonymous | `Plane.AnonymousRobots` | `Plane/Robots.lean` |
| the goal of the family | `Specs.ReachesMutualVisibility`, read as `Goal`, `GoalTerminating`, `GoalPermanent` and `GoalFat` | `Specs/Plane.lean`, `Survey/MutualVisibility/Goal.lean` |
| the model of each variant | PENDING | `Survey/MutualVisibility/<Variant>.lean` |
| the **epoch measure** (the number of epochs of an asynchronous execution) | PENDING | `Common/Goals.lean` |

## The obligations

One row per generated obligation of `Claims.mutual_visibility`.  The *faithfulness* notes
refer to the requirements **R1–R8** of the section "What the model must have" below; "(TEAM
k)" marks a row whose proof in a fixed-team model would be a one-team claim.

| # | variant | obligation | kind | the statement, in words | goal | status |
|---|---|---|---|---|---|---|
| 1 | `lights` | `obligation_DiLuna2017Mutual_lights_0` | result | some algorithm with at most 2 colours meets the goal in every instance it admits, in finite time (*Shrink*, Theorem 1.1(b)) | `GoalTerminating` | PROVED (`LightsTwoColour.obligation_DiLuna2017Mutual_lights_0_discharged`) — hub task 1968, accepted 29 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — 6 Nov 2026: the team-two case is trivial (two robots at distinct points already see each other; the idle program, `TeamTwo.lean`), so it is recorded but not booked as a sub-family result (more demanding than the source until halting is routed: the goal reads positional stopping, `StoppedFrom`; engine task #1405) |
| 2 | `lights` | `obligation_Sharma2016Complete_lights_1` | result | some algorithm with at most 12 colours, time `O(1)` | `GoalTerminating` | PROVED (`LightsRemaining.obligation_Sharma2016Complete_lights_1_discharged`) — hub task 918, accepted 24 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: by our own 5-colour program with a non-computable target function (#7005); the 12-colour, 13-round algorithm of [Sharma2016Complete] Theorem 5 is not formalised; teams of at least two robots. Earlier: STATED ONLY (uniform `ClaimT` on every team; model generated, time measured in epochs; needs the 12-colour `O(1)` algorithm [Sharma2016Complete] in the engine; at team 2 the idle program would be a degenerate `O(1)` witness, not proved here) |
| 3 | `lights` | `obligation_lb_DiLuna2017Mutual_lights_0` | lower bound | no algorithm with at most 1 colour that admits an instance meets the goal in every instance it admits (uniform `QuestionOnT`; `n` unknown) | `GoalTerminating` | NOT STATED (hub task 292 row 3, 25 Nov 2026): one colour fails only under irrevocable termination ([DiLuna2017Mutual] §7 p.55); the model reads weak termination, which fn.1 p.55 leaves open; restated after engine task #1405 |
| 4 | `lights` | `obligation_optimal_colours_lights_upper` | optimality | some algorithm with at most 2 colours (upper half of the tightness) | `GoalTerminating` | PROVED (`LightsTwoColour.obligation_optimal_colours_lights_upper_discharged`) — hub task 1968, accepted 29 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (upper half, repair 6; = row 1, `Readiness.optimal_colours_lights_upper_of`; the lower half is NOT STATED with row 3, #1405) |
| 5 | `lights` | `obligation_optimal_time_lights_upper` | optimality | some algorithm with at most **12** colours runs in time `O(1)` | `GoalTerminating` | PROVED (`LightsRemaining.obligation_optimal_time_lights_upper_discharged`) — hub task 918, accepted 24 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: by our own 5-colour program with a non-computable target function (#7005); the 12-colour, 13-round algorithm of [Sharma2016Complete] Theorem 5 is not formalised; teams of at least two robots. Earlier: STATED ONLY — 6 Nov 2026: the generator now uses the 12 colours of the cited constant-time result. A uniform proof remains open. |
| 6 | `lights-ssync-nonrigid` | `obligation_DiLuna2017Mutual_lights_ssync_nonrigid_0` | result | some algorithm with at most 3 colours, finite time (Theorem 1.2(c)) | `GoalTerminating` | PROVED (`LightsSsyncNonrigidRemaining.obligation_DiLuna2017Mutual_lights_ssync_nonrigid_0_discharged`) — hub task 919, accepted 29 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — 6 Nov 2026: the team-two case is trivial (two robots at distinct points already see each other; the idle program, `TeamTwo.lean`), so it is recorded but not booked as a sub-family result ; the source algorithms terminate explicitly, the model has positional stopping only (`StoppedFrom`); a source-proof transfer needs terminal-view stability or the round-based halt of engine task #1405 (hub task 294, C-b) |
| 7 | `lights-ssync-nonrigid` | `obligation_Sharma2015Optimal_lights_ssync_nonrigid_1` | result | some algorithm with at most 2 colours, finite time, knowing neither `δ` nor `n` | `GoalTerminating` | PROVED (`Sharma2015Optimal.obligation_Sharma2015Optimal_lights_ssync_nonrigid_1_discharged`) — hub task 1706, accepted 29 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — 6 Nov 2026: the team-two case is trivial (two robots at distinct points already see each other; the idle program, `TeamTwo.lean`), so it is recorded but not booked as a sub-family result ; the source algorithms terminate explicitly, the model has positional stopping only (`StoppedFrom`); a source-proof transfer needs terminal-view stability or the round-based halt of engine task #1405 (hub task 294, C-b) |
| 8 | `lights-ssync-nonrigid` | `obligation_lb_DiLuna2017Mutual_lights_ssync_nonrigid_0` | lower bound | no 1-colour algorithm (uniform `QuestionOnT`; `n` unknown) | `GoalTerminating` | NOT STATED (hub task 294 C-a, 25 Nov 2026): one colour fails only under irrevocable termination ([DiLuna2017Mutual] §7 p.55); the model reads weak termination, which fn.1 p.55 leaves open; restated after engine task #1405 |
| 9 | `lights-ssync-nonrigid` | `obligation_optimal_colours_lights_ssync_nonrigid_upper` | optimality | some algorithm with at most 2 colours (upper half of the tightness) | `GoalTerminating` | PROVED (`LightsSsyncNonrigidRemaining.obligation_optimal_colours_lights_ssync_nonrigid_upper_discharged`) — hub task 919, accepted 29 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (one half, repair 6; it is the proposition of row 7, `Readiness.optimal_colours_lights_ssync_nonrigid_upper_of`; the lower half is NOT STATED with row 8, pending #1405) |
| 10 | `fsta-ssync` | `obligation_Bhagat2019Visibility_fsta_ssync_0` | result | some FSTA algorithm with at most 2 internal colours, finite time | `GoalTerminating` | PROVED (`FstaSsyncRemaining.obligation_Bhagat2019Visibility_fsta_ssync_0_discharged`) — hub task 920, accepted 28 Nov 2026 (User instruction of 18 Nov 2026 to verify, accept and commit). Earlier: STATED ONLY — 6 Nov 2026: the team-two case is trivial (two robots at distinct points already see each other; the idle program, `TeamTwo.lean`), so it is recorded but not booked as a sub-family result stronger than the source: deterministic choice rule for the randomized type-1 move (route #392); n ≥ 1 vs `Team.any` (hub task 291) |
| 11 | `fsta-ssync` | `obligation_lb_DiLuna2017Mutual_fsta_ssync_0` | lower bound | no 1-colour program (uniform `QuestionOnT` on every team; `n` unknown) | `GoalTerminating` | NOT STATED (hub task 291 C2, 25 Nov 2026): as row 3, the round runs have no halt (weak termination, [DiLuna2017Mutual] fn.1 p.55); restated after engine task #1405 |
| 12 | `fsta-ssync` | `obligation_optimal_colours_fsta_ssync_upper` | optimality | some algorithm with at most 2 colours (upper half of the tightness) | `GoalTerminating` | PROVED (`FstaSsyncRemaining.obligation_optimal_colours_fsta_ssync_upper_discharged`) — hub task 920, accepted 28 Nov 2026 (User instruction of 18 Nov 2026 to verify, accept and commit). Earlier: STATED ONLY (upper half, repair 6; = row 10, `Readiness.optimal_colours_fsta_ssync_upper_of`; the lower half is NOT STATED with row 11, #1405) |
| 13 | `fsta-ssync` | `open_fsta_ssync_mutual_visibility_0` | open question | solve mutual visibility with finite-state robots under ASYNC | `GoalTerminating` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True`; earlier: STATED ONLY (placeholder `True`; model generated) |
| 14 | `lights-async-time` | `obligation_DiLuna2017Mutual_lights_async_time_0` | result | some algorithm with at most 3 colours, finite time (Theorem 1.1(c)) | `GoalTerminating` | PROVED (`LineStart.obligation_DiLuna2017Mutual_lights_async_time_0_at_model_proof`) — hub task 1862, accepted 28 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — 6 Nov 2026: the team-two case is trivial (two robots at distinct points already see each other; the idle program, `TeamTwo.lean`), so it is recorded but not booked as a sub-family result (FAITHFUL after `terminate` is routed, #293 F1(a): `terminate := true` routed by the 2b of 25 Nov 2026; the goal is still `StoppedFrom` until engine task #1405) |
| 15 | `lights-async-time` | `obligation_Sharma2015Optimal_lights_async_time_1` | result | some algorithm with at most 2 colours, finite time | `GoalTerminating` | STATED ONLY — 6 Nov 2026: the team-two case is trivial (two robots at distinct points already see each other; the idle program, `TeamTwo.lean`), so it is recorded but not booked as a sub-family result (FAITHFUL after `terminate` is routed, #293 F1(a): `terminate := true` routed by the 2b of 25 Nov 2026; the goal is still `StoppedFrom` until engine task #1405) |
| 16 | `lights-async-time` | `obligation_Sharma2017Logarithmic_lights_async_time_2` | result | some algorithm with at most 25 colours, time `O(log n)` | `GoalTerminating` | PROVED (`LightsAsyncTime.Sharma2017Logarithmic.obligation_Sharma2017Logarithmic_lights_async_time_2_discharged`) — hub tasks 1733 and 1701, accepted 30 Dec 2026, Lean 1b13816be (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: own program with 15 colours and a constant number of epochs, not the printed 25-colour algorithm of [Sharma2017Logarithmic], which is not stated in Lean; its targets are chosen with the axiom of choice (non-computable) and moves are exact reals, which the model allows. |
| 17 | `lights-async-time` | `obligation_Sharma2021Constant_lights_async_time_3` | result | some algorithm with at most 47 colours, time `O(1)` (epochs) | `GoalTerminating` | PROVED (`LightsAsyncTime.Sharma2021Constant.obligation_Sharma2021Constant_lights_async_time_3_discharged`) — hub tasks 1738 and 1702, accepted 30 Dec 2026, Lean 8ee189d27 and f15678b6d (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: own program with 15 colours and a constant number of epochs (the program of row 16), not the printed 47-colour algorithm of [Sharma2021Constant], which is NOT STATED; its targets are chosen with the axiom of choice (non-computable) and moves are exact reals, which the model allows. |
| 18 | `lights-async-time` | `obligation_lb_DiLuna2017Mutual_lights_async_time_0` | lower bound | no 1-colour algorithm (uniform `QuestionOnT`; `n` unknown) | `GoalTerminating` | NOT STATED (hub task 293 F1, 25 Nov 2026): weak termination ([DiLuna2017Mutual] fn.1 p.55); restated after engine task #1405 |
| 19 | `lights-async-time` | `obligation_lb_Sharma2021Constant_lights_async_time_1` | lower bound | every program that meets the goal on every admitted instance has an admitted instance needing at least one epoch (or with unbounded time) | `GoalTerminating` | PROVED (`TimeLower.obligation_lb_Sharma2021Constant_lights_async_time_1_discharged`) — hub task 1703, accepted 7 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; booked 22 Dec 2026 after a scan of the library). Earlier: STATED ONLY (the statement defect is fixed (6 Nov 2026): the row now reads the time, as the constant lower bound of uniform circle formation, with no growth clause; the former refutation of the fixed-team shape is withdrawn; a proof would count only with a solver of every team, i.e. row 17) |
| 20 | `lights-async-time` | `obligation_optimal_time_lights_async_time` | optimality | `O(1)` epochs with at most 47 colours (`ClaimT`, every team) and row 19 | `GoalTerminating` | STATED ONLY (rows 17 and 19, `Readiness.optimal_time_lights_async_time_iff`; the former refutation is withdrawn with row 19's) |
| 21 | `lights-async-time` | `open_lights_async_time_mutual_visibility_0` | open question | fewer colours with `O(1)` epochs | `GoalTerminating` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True`; earlier: STATED ONLY (placeholder `True`; model generated) |
| 22 | `lights-async-time` | `open_lights_async_time_mutual_visibility_1` | open question | time bounds with non-rigid moves | `GoalTerminating` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True`; earlier: STATED ONLY (placeholder `True`; model generated) |
| 23 | `lights-async-one-axis` | `obligation_DiLuna2017Mutual_lights_async_one_axis_0` | result | some algorithm with at most 3 colours, finite time (Theorem 1.2(d)) | `GoalTerminating` | PROVED (`DiLunaThreeColours.obligation_DiLuna2017Mutual_lights_async_one_axis_0_discharged`) — hub task 1861, accepted 28 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; goal of 28 Nov 2026: reach 50% proved). Earlier: STATED ONLY — 6 Nov 2026: the team-two case is trivial (two robots at distinct points already see each other; the idle program, `TeamTwo.lean`), so it is recorded but not booked as a sub-family result (ASYNC: `terminate := true` routed by the 2b of 25 Nov 2026, hub task 292; the goal is still `StoppedFrom` until engine task #1405, so the row is more demanding than the source) |
| 24 | `lights-async-one-axis` | `obligation_Sharma2015Optimal_lights_async_one_axis_1` | result | some algorithm with at most 2 colours, finite time | `GoalTerminating` | STATED ONLY — 6 Nov 2026: the team-two case is trivial (two robots at distinct points already see each other; the idle program, `TeamTwo.lean`), so it is recorded but not booked as a sub-family result (ASYNC: `terminate := true` routed by the 2b of 25 Nov 2026, hub task 292; the goal is still `StoppedFrom` until engine task #1405, so the row is more demanding than the source) |
| 25 | `lights-async-one-axis` | `obligation_Poudel2021FaultTolerant_lights_async_one_axis_2` | result | some algorithm with at most 3 colours, time `O(n)` epochs | `GoalTerminating` | PROVED (`Poudel2021FaultTolerant.obligation_Poudel2021FaultTolerant_lights_async_one_axis_2_discharged`) — hub task 1705, accepted 28 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'; goal of 28 Nov 2026: reach 50% proved). Earlier: STATED ONLY (team class `n ≥ 3` of the source, Theorem 1.1 of [Poudel2021FaultTolerant]; time measured in epochs (R5); needs the survey's algorithm in the engine with opacity) (ASYNC: `terminate := true` routed by the 2b of 25 Nov 2026, hub task 292; the goal is still `StoppedFrom` until engine task #1405, so the row is more demanding than the source) |
| 26 | `lights-async-one-axis` | `obligation_lb_DiLuna2017Mutual_lights_async_one_axis_0` | lower bound | no 1-colour algorithm (uniform `QuestionOnT`) | `GoalTerminating` | NOT STATED (hub task 292 row 9, 25 Nov 2026): one colour fails only under irrevocable termination ([DiLuna2017Mutual] §7 p.55); weak termination is left open by fn.1 p.55; restated after engine task #1405 |
| 27 | `lights-async-one-axis` | `obligation_optimal_colours_lights_async_one_axis_upper` | optimality | some algorithm with at most 2 colours (upper half of the tightness) | `GoalTerminating` | STATED ONLY (upper half, repair 6; = row 24, `Readiness.optimal_colours_lights_async_one_axis_upper_of`; the lower half is NOT STATED with row 26, #1405) |
| 28 | `lights-async-one-axis` | `open_lights_async_one_axis_mutual_visibility_0` | open question | non-rigid ASYNC without axis agreement, ideally with 2 colours | `GoalTerminating` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True`; earlier: STATED ONLY (placeholder `True`; model generated) |
| 29 | `lights-fsync-chirality` | `obligation_Vaidyanathan2015Log_lights_fsync_chirality_0` | result | some algorithm with at most 12 colours, time `O(log n)` | `GoalTerminating` | PROVED (`Vaidyanathan2015Log.obligation_Vaidyanathan2015Log_lights_fsync_chirality_0_discharged`) — hub task 1710, accepted 16 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (team class `n ≥ 4` of the source, Theorem 11 of [Vaidyanathan2015Log]; time measured (R5); needs the survey's algorithm in the engine with opacity) |
| 30 | `lights-fsync-chirality` | `open_lights_fsync_chirality_mutual_visibility_0` | open question | a lower bound on the rounds; drop chirality and crossing paths | `GoalTerminating` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True`; earlier: STATED ONLY (placeholder `True`; model generated) |
| 31 | `fat` | `obligation_Bhagat2024Fat_fat_0` | result | some algorithm with `O(1)` colours, time `O(n)` epochs, unit discs | `GoalFat` | PROVED (`FatRemaining.obligation_Bhagat2024Fat_fat_0`) — hub task 924, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Reading (coordinator ruling 23 Dec 2026): contact at arrival is a collision and endpoint contact blocks sight (both stricter than the source); complete sight once and collision-freedom for ever, the source's detection of completion and termination (§3.6) is NOT FORMALISED (weaker); the program is a repaired version of the algorithm (deviations (i)-(xv) in `Rows/Fat/Bhagat2024Fat/Program.lean`), not a transcription. The qualification quoted next describes the model before #718 and no longer applies. Earlier: STATED ONLY (team class `n ≥ 3`, Theorem 1 of [Bhagat2024Fat]; time in epochs (R5); unit known since hub task 290) — model-fidelity qualification (hub task 290, 25 Nov 2026): centre-segment sight stricter than [Bhagat2024Fat] §2 p. 86, collisions only at sampled states with touching allowed, no completion; incomparable with the source; not creditable until the #718 reading |
| 32 | `fat` | `open_fat_mutual_visibility_0` | open question | non-rigid moves; SSYNC and ASYNC versions of the 2-colour FSYNC algorithm | `GoalFat` | NOT STATED (hub task 290 C-d, 25 Nov 2026): text only (`OPEN_NOT_STATED`), other movement, scheduler or frame models ([Alsaedi2022Fat] §5 p. 16; [Bhagat2024Fat] §4 p. 93); earlier: VACUOUS (placeholder `True`) |
| 33 | `fat` | `open_fat_mutual_visibility_1` | open question | ASYNC, non-rigid, no axis agreement, for fat robots | `GoalFat` | NOT STATED (hub task 290 C-d, 25 Nov 2026): text only (`OPEN_NOT_STATED`), other movement, scheduler or frame models ([Alsaedi2022Fat] §5 p. 16; [Bhagat2024Fat] §4 p. 93); earlier: VACUOUS (placeholder `True`) |
| 34 | `fat-fsync` | `obligation_Sharma2018Fat_fat_fsync_0` | result | some algorithm with at most 9 colours, time `O(n)` | `GoalFat` | STATED ONLY (uniform `ClaimT` on every team; model generated, time measured in epochs (R5); needs the survey's algorithm in the engine with opacity) (incomparable with the sources: centre-segment sight stricter, collisions sampled at round ends and touching allowed; not creditable before #718, hub task 291 C-a; the unit is now known, M1) |
| 35 | `fat-fsync` | `obligation_Alsaedi2022Fat_fat_fsync_1` | result | some algorithm with at most 2 colours, time `O(n)` | `GoalFat` | PROVED (`FatFsyncRemaining.obligation_Alsaedi2022Fat_fat_fsync_1_at_model_proof`) (REVIEWED MODEL: `model_fat_fsync_alsaedi`) — hub task 925, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (uniform `ClaimT` on every team; model generated, time measured in epochs (R5); needs the survey's algorithm in the engine with opacity) (incomparable with the sources: centre-segment sight stricter, collisions sampled at round ends and touching allowed; not creditable before #718, hub task 291 C-a; the unit is now known, M1); proof submitted 22 Dec 2026 (hub task 925: `FatFsyncRemaining.obligation_Alsaedi2022Fat_fat_fsync_1_at_model_proof`, `MobilityMatters/Survey/MutualVisibility/Rows/FatFsyncRemaining.lean`; independent automated review ok; coordinator acceptance pending) |
| 36 | `fat-fsync` | `obligation_lb_Alsaedi2022Fat_fat_fsync_0` | lower bound | no 1-colour algorithm (uniform `QuestionOnT`); inherited from point robots, not reproved for discs | `GoalFat` | NOT STATED (hub task 291 C1, 25 Nov 2026): inherited from point robots, not reproved for discs; `GoalFat` reads sight once; restated after #718 and #1405 |
| 37 | `fat-fsync` | `obligation_optimal_colours_fat_fsync_upper` | optimality | some algorithm with at most 2 colours (upper half of the tightness) | `GoalFat` | PROVED (`FatFsyncRemaining.obligation_optimal_colours_fat_fsync_upper_at_model_proof`) (REVIEWED MODEL: `model_fat_fsync_alsaedi`) — hub task 925, accepted 22 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (upper half, repair 6; = row 35 with its time bound forgotten, `Readiness.optimal_colours_fat_fsync_upper_of`; the lower half is NOT STATED with row 36); proof submitted 22 Dec 2026 (hub task 925: `FatFsyncRemaining.obligation_optimal_colours_fat_fsync_upper_at_model_proof`, `MobilityMatters/Survey/MutualVisibility/Rows/FatFsyncRemaining.lean`; independent automated review ok; coordinator acceptance pending) |
| 38 | `crash` | `obligation_Aljohani2018Faults_crash_0` | result | some algorithm with at most 3 colours, finite time, one crash | `GoalTerminating` | PROVED (`Aljohani2018Faults.obligation_Aljohani2018Faults_crash_0_discharged`) — hub task 1717, accepted 24 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Own repaired program `ProgramTwo.alProgramTwo` (hub #6921), an existence claim; the printed Algorithms 1-3, read literally, are refuted (`alProgram_not_solves`). Earlier: STATED ONLY (one crash, the goal on the correct robots (R6); team class `n ≥ 3`, from Theorem 1.1 of [Aljohani2018Faults] -- the survey's record of the row has no team precondition, the paper does; needs the 3-colour algorithm of [Aljohani2018Faults]; weaker readings recorded (#289)) |
| 39 | `crash` | `open_crash_mutual_visibility_0` | open question | three or more crashes, and 2 colours | `GoalTerminating` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True`; earlier: STATED ONLY (placeholder `True`; model generated) |
| 40 | `crash-one-axis` | `obligation_Poudel2021FaultTolerant_crash_one_axis_0` | result | some algorithm with at most 3 colours, time `O(n)` epochs, team class `n ≥ 3`, mobility faults | — | PROVED (`Poudel2021FaultTolerant.obligation_Poudel2021FaultTolerant_crash_one_axis_0_discharged`), at the hand-written `model_crash_one_axis` (bound 23 Dec 2026) — hub task 6467, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (NO MODEL: faults = mobility not assembled, engine finding PE-mobility-faults; source: Theorem 1.1 of [Poudel2021FaultTolerant], any `f ≤ n` mobility faults, a faulty robot's light keeps working) — hub task 632, 21 Nov 2026: the withdrawn crash-model reading (crash budget 1) is no longer the statement's model; proof submitted 23 Dec 2026 (hub task 6467: `Poudel2021FaultTolerant.obligation_Poudel2021FaultTolerant_crash_one_axis_0_discharged`, MobilityMatters/Survey/MutualVisibility/Rows/CrashOneAxis.lean; independent automated review ok; coordinator acceptance pending) |
| 41 | `crash-one-axis` | `obligation_lb_DiLuna2017Mutual_crash_one_axis_0` | lower bound | no 1-colour algorithm (uniform `QuestionOnT`) | — | PROVED (`Part2.obligation_lb_DiLuna2017Mutual_crash_one_axis_0_discharged`) — hub task 6807, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Own argument through one mobility fault, under weak termination; the source's fault-free claim with irrevocable termination ([DiLuna2017Mutual] §7, pp. 54-55) is NOT what is proved, and the fault-free question under weak termination (its footnote 1, p. 55) stays open. Earlier: STATED ONLY (bound to the hand-written `model_crash_one_axis` since 23 Dec 2026, hub task 827; source: Section 7 of [DiLuna2017Mutual], uniform `QuestionOnT` on every team, `n` unknown, faithful as a shape since 6 Nov 2026 (R4); the full argument has a gap even on paper, `Variants/MutualVisibility/Lights.lean`). **Precondition not encoded** (hub task 632, 21 Nov 2026): the source's bound is for the fault-free setting with `n` unknown; the statement's class is `fun _ => True` and does not restrict the instances to fault-free runs, so over a model with mobility faults it is not the source's claim. The statement is unchanged; a restatement needs a separate coordinator ruling; proof submitted 23 Dec 2026 (hub task 6807: `RowsCrashOneAxis.Part2.obligation_lb_DiLuna2017Mutual_crash_one_axis_0_discharged`, MobilityMatters/Survey/MutualVisibility/Rows/CrashOneAxis/Part2.lean; independent automated review ok; coordinator acceptance pending) |
| 42 | `crash-one-axis` | `open_crash_one_axis_mutual_visibility_0` | open question | several crashes when a crashed robot's light freezes too | `GoalTerminating` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True`; earlier: STATED ONLY (placeholder `True`; model generated) |
| 43 | `crash-one-axis` | `open_crash_one_axis_mutual_visibility_1` | open question | two colours in ASYNC with crashes | `GoalTerminating` | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS — 11 Nov 2026: the generated statement is the placeholder `True`; earlier: STATED ONLY (placeholder `True`; model generated) |
| 44 | `crash-ssync` | `obligation_Shukla2026BudgetConstrained_crash_ssync_0` | result | some algorithm with at most 12 colours, time `O(n)` epochs, mobility faults | `GoalTerminating` | PROVED (`RowsCrashSsync.obligation_Shukla2026BudgetConstrained_crash_ssync_0_at_model_proof`) — hub task 7034, accepted 24 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: own program (4 colours, 3k + 1 epochs), the printed 12-colour algorithm is NOT STATED; every robot terminates, faulty ones too; `P*` and the remaining budget are in every Look. Earlier: STATED ONLY (bound 24 Dec 2026 to the hand-written `model_crash_ssync`, hub task 6908); the 12-colour program is not proved, and the lower half is row `obligation_lb_DiLuna2017Mutual_crash_ssync_0`; proof submitted 24 Dec 2026 (hub task 7034: `RowsCrashSsync.obligation_Shukla2026BudgetConstrained_crash_ssync_0_at_model_proof`, `MobilityMatters/Survey/MutualVisibility/Rows/CrashSsync.lean`; independent automated review ok; coordinator acceptance pending) |
| 45 | `crash-ssync` | `obligation_lb_DiLuna2017Mutual_crash_ssync_0` | lower bound | no 1-colour program (uniform `QuestionOnT` on every team; `n` unknown) | `GoalTerminating` | PROVED (`Models.cs_lb_row`) — hub task 6908, accepted 24 Dec 2026, Lean a4486ef5a; bound 24 Dec 2026 to the hand-written `model_crash_ssync`. Caveat: own argument through mobility faults; the source's fault-free bound is NOT STATED; rests on the reading that faulty robots terminate too, without it the bound is open here |
| 46 | `crash-ssync` | `open_crash_ssync_mutual_visibility_0` | open question | the budget-constrained problem without a common reference point or axis agreement | `GoalTerminating` | NOT STATED (hub task 290 C-d, 25 Nov 2026): text only (`OPEN_NOT_STATED`); earlier: VACUOUS (placeholder `True`) |
| 47 | `crash-ssync` | `open_crash_ssync_mutual_visibility_1` | open question | does the budget-constrained algorithm extend to ASYNC | `GoalTerminating` | NOT STATED (hub task 290 C-d, 25 Nov 2026): text only (`OPEN_NOT_STATED`); earlier: VACUOUS (placeholder `True`) |
| 48 | `byzantine` | `obligation_lb_Aljohani2018Faults_byzantine_0` | lower bound | no uniform program meets the goal on every instance of the exact team three with one Byzantine robot (`QuestionOnT M (fun _ => True) (Bound.exact 3)`) | `GoalTerminating` | PROVED — `Proofs.proof_lb_Aljohani2018Faults_byzantine_0` (`Proofs.byzantine_questionT`, from the fixed-team `Proofs.byzantine_question_fixed` through `Assemble.Plane.assembleT_questionOnT_of_fixed`): an actual run of the engine with the opaque *Look* (all robots active, compass frames, rigid moves) in which the robots `0`, `1` follow the program and the Byzantine robot `2` sits at their midpoint from the start on; non-vacuity: `Proofs.byzantine_three_inhabitedT` (a uniform program covers a team-3 instance) and `Proofs.byzantine_two_metT` (the uniformized idle program of two robots meets the goal on an admitted team-2 instance, every Byzantine run included); bundled in `Proofs.byzantine_row_with_witnesses` |
| 49 | `byzantine` | `obligation_optimal_colours_byzantine` | optimality | the same statement as row 48 ("colours: impossible for `n = 3`") | `GoalTerminating` | PROVED — `Proofs.proof_optimal_colours_byzantine` (the same statement and proof as row 48; same witnesses) |
| 50 | `byzantine` | `obligation_optimal_time_byzantine` | optimality | the same statement as row 48 ("time: impossible for `n = 3`") | `GoalTerminating` | PROVED — `Proofs.proof_optimal_time_byzantine` (the same statement and proof as row 48; same witnesses) |
| 51 | `lights-async-time` | `obligation_optimal_colours_lights_async_time_upper` | optimality | the upper halves: 2 colours in finite time and 47 colours in O(1) time | `GoalTerminating` | STATED ONLY (upper halves only: rows 15 ∧ 17; the lower half is NOT STATED with row 18, hub task 293 F1, #1405) |
| 52 | `lights-fsync-chirality` | `obligation_optimal_colours_lights_fsync_chirality` | optimality | the survey's `Θ(1)`: the statement of row 29 (at most 12 colours, `O(log n)` rounds, team class `n ≥ 4`); no colour lower bound is recorded, the trivial half is not stated | `GoalTerminating` | PROVED (`Remaining.obligation_optimal_colours_lights_fsync_chirality_discharged`) — hub task 923, accepted 16 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — 14 Nov 2026, hub task 36: new definition (the conjunction of the rows named; `COLOUR_ORDER_OPTIMALITY` of `scripts/formalize.py`); no proof asked, none written |
| 53 | `fat` | `obligation_optimal_colours_fat` | optimality | the survey's `Θ(1)`: the statement of row 31 (`O(1)` colours, `O(n)` epochs, team class `n ≥ 3`); no colour lower bound is recorded, the trivial half is not stated | `GoalFat` | PROVED (`FatRemaining.obligation_optimal_colours_fat`) — hub task 924, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Reading (coordinator ruling 23 Dec 2026): contact at arrival is a collision and endpoint contact blocks sight (both stricter than the source); complete sight once and collision-freedom for ever, the source's detection of completion and termination (§3.6) is NOT FORMALISED (weaker); the program is a repaired version of the algorithm (deviations (i)-(xv) in `Rows/Fat/Bhagat2024Fat/Program.lean`), not a transcription. Same proposition as row 31; no colour lower bound is stated. The qualification quoted next describes the model before #718 and no longer applies. Earlier: STATED ONLY (row 31's statement), with row 31's model-fidelity qualification (hub task 290, 25 Nov 2026): centre-segment sight stricter than [Bhagat2024Fat] §2 p. 86, collisions only at sampled states with touching allowed, no completion; incomparable with the source; not creditable until the #718 reading |
| 54 | `crash` | `obligation_optimal_colours_crash` | optimality | the survey's `Θ(1)`: the statement of row 38 (at most 3 colours, one crash, team class `n ≥ 3`); no colour lower bound is recorded, the trivial half is not stated | `GoalTerminating` | PROVED (`CrashRemaining.obligation_optimal_colours_crash_discharged`) — hub task 926, accepted 24 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Own repaired program `ProgramTwo.alProgramTwo` (hub #6921), an existence claim; the printed Algorithms 1-3, read literally, are refuted (`alProgram_not_solves`). Upper half only; no lower bound on colours. Earlier: STATED ONLY — 14 Nov 2026, hub task 36: new definition (the conjunction of the rows named; `COLOUR_ORDER_OPTIMALITY` of `scripts/formalize.py`); no proof asked, none written |
| 55 | `crash-one-axis` | `obligation_optimal_colours_crash_one_axis` | optimality | the survey's "2 or 3 colours" (not a tightness: the bounds do not meet): rows 40 (3 colours suffice) and 41 (no 1-colour algorithm); whether 2 suffice stays open (row 43) | — | PROVED (`RowsCrashOneAxis.OptimalColours.obligation_optimal_colours_crash_one_axis_discharged`) — hub task 6808, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). The pair of rows 40 and 41: an interval (2 or 3 colours), not a tight bound; the upper half is for `N ≥ 3`, the lower half uses a mobility fault and programs that must solve every admitted team, and is not the source's fault-free claim. Earlier: STATED ONLY (NO MODEL: faults = mobility not assembled, engine finding PE-mobility-faults; sources: [Poudel2021FaultTolerant] Theorem 1.1, [DiLuna2017Mutual] Section 7; the conjunction of `COLOUR_ORDER_OPTIMALITY` of `scripts/formalize.py`, new since 14 Nov 2026, hub task 36; no proof asked, none written). Hub task 632, 21 Nov 2026: the docstring no longer calls the conjunction tight; the lower half inherits row 41's unencoded fault-free precondition |
| 56 | `crash-ssync` | `obligation_optimal_colours_crash_ssync` | optimality | the survey's "between 2 and 12 colours": rows 44 (12 colours suffice) and 45 (no 1-colour program); the exact minimum stays open | `GoalTerminating` | PROVED (`RowsCrashSsync.obligation_optimal_colours_crash_ssync_at_model_proof`) — hub task 7034, accepted 24 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: own program (4 colours, 3k + 1 epochs), the printed 12-colour algorithm is NOT STATED; every robot terminates, faulty ones too; `P*` and the remaining budget are in every Look. Earlier: STATED ONLY (bound 24 Dec 2026 to the hand-written `model_crash_ssync`, hub task 6908); the 12-colour program is not proved, and the lower half is row `obligation_lb_DiLuna2017Mutual_crash_ssync_0`; proof submitted 24 Dec 2026 (hub task 7034: `RowsCrashSsync.obligation_optimal_colours_crash_ssync_at_model_proof`, `MobilityMatters/Survey/MutualVisibility/Rows/CrashSsync.lean`; independent automated review ok; coordinator acceptance pending) |

## The rows ranked by value per effort

Every variant has a model now.  The ranking is the order in which the open rows should be
attacked.

| rank | rows | value | effort | why open, and is the statement faithful |
|---|---|---|---|---|
| done | 48, 49, 50 (`byzantine`) | 3 rows, one theorem | — | PROVED over the generated (uniform) model (`Proofs.byzantine_questionT`), with non-vacuity witnesses |
| 1 | 5 | 1 statement defect | low (generator) | 5 now uses the 12 colours of the `O(1)` result. The defects of rows 11, 19 and 45 are fixed (6 Nov 2026) |
| 2 | 3, 4, 8, 9, 11, 12, 18, 20, 26, 27, 36, 37, 41, 45 | lower bounds and optimality rows | high | faithful since R4 (uniform program, `n` unknown); the one-colour impossibility of [DiLuna2017Mutual] §7 has a gap even on paper (`Variants/MutualVisibility/Lights.lean`); the optimality rows reduce to their result and lower-bound rows (`Readiness.*_of`) |
| 3 | 1, 6, 7, 10, 14, 15, 23, 24, 38 | 9 finite-time upper bounds (eight proved for team two only) | very high: *Shrink* or Sharma's / Bhagat's / Aljohani's algorithms in the engine with opacity, for every team | full all-team claims remain open; the team-two restrictions are proved |
| 4 | 2, 16, 17, 19, 25, 29, 31, 34, 35, 40, 44 | 10 timed upper bounds and the constant time row | very high | the time is measured (R5); row 19 needs a solver of every team to be non-vacuous |
| 5 | 13, 21, 22, 28, 30, 32, 33, 39, 42, 43, 46, 47 | the 12 open questions | none possible | placeholders `True`; the questions name no measure the model can state |

## What the model has (5 Nov 2026, evening)

The assembler change described here earlier is **made** (`MobilityMatters/Assemble/Plane.lean`;
generator `scripts/generate_models.py`, family entry `mutual-visibility`).

* **R1 — the goal: DONE.**  `PlaneFamily.mutualVisibility` and `VisibilityReading`
  (`goal`/`terminating`/`permanent`/`fat`, field `PlaneGoal.visibilityReading`);
  `PlaneGoal.holds` reads `Survey.MutualVisibility.Goal`, `GoalTerminating`, `GoalPermanent`
  or `GoalFat` (`mutualVisibilityHolds`) on the run of positions.  The generator gives the
  two `fat` variants the reading `fat` and the others `terminating`.  Termination is read as
  "stopped from `T` on" (the engine has no terminated state).
* **R2 — opacity in the *Look*: DONE**, for every plane family.  `PlaneAlgo.system` keeps the
  *Look* of `planeLightSystem` for transparent variants (definitionally: no proof about a
  transparent variant changed) and uses `sightLook` for opaque ones: the snapshot is built
  from the robots in sight, `PlaneBody.sight` = `Plane.SeesOpaque` for point robots and
  `Survey.MutualVisibility.SeesFat` for fat robots, applied to the robots the visibility
  reaches (`sightRobots`).  The light constraints hold for the opaque look
  (`planeSightSystem_oblivious`/`_fsta`/`_fcom`/`_lumi`).  Every variant of the family is
  opaque (the level-0 value, not recorded).
* **R3 — distinct starts: DONE.**  `PlaneWorld.WellFormed` asks `Function.Injective
  w.2.start` for the family; the fat variants also have `FatConfig` (the body).
* **R4 — uniform algorithms: DONE (6 Nov 2026).**  The models are `Plane.assembleT`: the
  algorithm is one `PlaneUniformProgram` (its view and palette do not depend on the team), run
  by the team of the instance (`model_*_teamAt`); the generated obligations quantify over the
  team class of their sources (Status line).  Before the switch the algorithm was a program of
  a fixed team (`Σ k, PlaneProgram axes k`, `admits alg w := alg.1 = w.1.1`), so the robots
  knew `n`; the consequences of that shape (the one-colour lower bounds and colour-optimality
  rows false, the finite-time rows with degenerate team-2 witnesses) are kept as lemmas about
  `Assemble.Plane.assemble` in `Proofs.lean` (`idle_two_solves_faultFree`,
  `not_questionOn_one_colour`, `not_colourComplexity_two`, `claim_finite_team_two`) and no
  longer speak of the generated rows.  The survey's preconditions `n ≥ 3`, `n ≥ 4` are the team
  classes of rows 25, 29, 31, 38, 40 and 44.
* **R5 — measured time: DONE** (the assembler change of 5 Nov 2026), and the family reads its
  goal at the round `T` (`mutualVisibilityFrom`: no collision ever, and visibility by `T`
  (`goal`, `fat`), from `T` on (`permanent`), or from `T` on while stopped
  (`terminating`)), monotone in `T` (`mutualVisibilityFrom_mono`).
* **R6 — faults: DONE.**  The faulty variants set `gatheringKind := .correct`: for every fault
  witness of the run (Byzantine: every set of at most `faultBudget` robots outside which the
  run follows the program; crash: every crash datum), the **correct** robots never collide,
  see each other -- in the whole configuration, so faulty robots are obstacles -- and stop.
  The budget of `byzantine` is `1` (the default `faults = byzantine` with the generator's
  budget `1`), of the crash variants `1`.
* **R7** — the axis values exist (`fsta`, `fat`, `one-axis`, `compass`, `chirality`,
  `nonRigid 1`).  The two `fat` variants record `body = fat`, the level-0 value, so the
  generator writes it down through the new field `PlaneAxes.recorded` (only for this
  family: `PLANE_RECORDED_FAMILIES`).
* **R8 — the size**: `M.size` counts the distinct points of the start, which is `n` under R3.

**Opacity in the other plane families.**  `gathering`: every routed variant is transparent,
so nothing changed (`crash-one-axis-opaque` still has no model, because the assembler does
not write the level-0 `opacity = opaque` the survey records; `PLANE_RECORDED_FAMILIES` would
route it, not switched on).  `pattern-formation`: the three opaque variants (`opaque-lights`,
`opaque-lights-compass`, `opaque-oblivious-compass`) now have the opaque *Look*.  Their team-2
proofs still hold (two robots never hide each other, `sightRobots_two`; the program of
`CompassTwo.lean` was adapted), the diagnosis "opacity is not in the engine" is removed
(`Scope.system_opaque_eq`, `opaque_oblivious_compass_iff` were false now), and the co-located
facts of `Scope.lean` are stated for transparent variants.

## The bounds of the survey that the model cannot state

These are the survey's optimality claims for which `Claims.mutual_visibility`
states **no** proposition, because the survey does not record the measure as an
exact value.  They are recorded as text in `Claims.lean`, and they will need the
model of their variant before they can be stated.

| variant | kind | the bound of the survey | status |
|---|---|---|---|
| `lights-ssync-nonrigid` | optimality | colours (tight): 2 or 3 colours | exactly 2 in the source halt setting (Sharma Thm 6 upper; Di Luna §7 lower, explicit termination); upper half `obligation_optimal_colours_lights_ssync_nonrigid_upper` stated (row 9), lower half NOT STATED pending #1405 (hub task 294) |
| `lights-ssync-nonrigid` | optimality | time (unknown): not analysed | unknown, no declaration |
| `lights-async-time` | optimality | colours (tight): Θ(1); exactly 2 colours for finite time, 47 for O(1) epochs | STATED since 14 Nov 2026 (row 51) |
| `lights-async-one-axis` | optimality | colours (tight): 2 or 3 colours | upper half `obligation_optimal_colours_lights_async_one_axis_upper` stated (row 27); lower half NOT STATED pending #1405 (hub task 292) |
| `lights-async-one-axis` | optimality | time (unknown): not analysed | unknown, no declaration |
| `lights-fsync-chirality` | optimality | colours (tight): Θ(1) | STATED since 14 Nov 2026 (row 52) |
| `lights-fsync-chirality` | optimality | time (unknown): O(1) is known in SSYNC with rigid moves [Sharma2016Complete], which needs no chirality but is not a weaker setting on every axis; the FSYNC result is [Sharma2016Complete] Thm 4 p.342 (9 rounds, 9 colours, N ≥ 1; contract-293 §8) | unknown, no declaration |
| `fat` | optimality | colours (tight): Θ(1) | STATED since 14 Nov 2026 (row 53) |
| `fat` | optimality | time (unknown) | PENDING model |
| `fat-fsync` | optimality | time (unknown) | PENDING model |
| `crash` | optimality | colours (tight): Θ(1) | STATED since 14 Nov 2026 (row 54) |
| `crash` | optimality | time (unknown) | no declaration (survey: unknown; source gives finite time only, §8 p.48) |

## What the goal file proves

The obligations are all waiting for the model of their variant, but the **goal**
of the family is already in place and checked:

* `Goal` is the specification `Specs.ReachesMutualVisibility`, reused rather than
  restated, and the goal of the family is the goal "no three robots are collinear"
  (`goal_iff_noThreeCollinear`, through `Specs.seesOpaque_all_iff`);
* the readings are ordered: `GoalTerminating` implies `GoalPermanent`, which
  implies `Goal` (`goalTerminating_imp_goalPermanent`, `goalTerminating_imp_goal`,
  `goalPermanent_imp_goal`); the fat reading is the strongest one, `GoalFat`
  implies `Goal` (`seesFat_imp_seesOpaque`, `goalFat_imp_goal`);
* the robots that stop in a configuration in which they all see each other never
  move again: the run is eventually constant (`goalTerminating_eventuallyConstant`);
* the permanent reading is the temporal goal of `Common/Goals.lean`
  (`goalPermanent_iff_eventuallyForever`), and the visibility part of the goal is
  the goal "the predicate holds in at least one round" (`visibility_iff_eventually`);
* every goal is **satisfiable** on a trivial instance -- two robots one unit apart
  (`goal_stillRun`), the same two robots stopping there (`goalTerminating_stillRun`,
  `goalPermanent_stillRun`), and two fat robots two units apart
  (`goalFat_stillFatRun`);
* every goal is **not trivially true**: three robots on a line, one unit apart,
  hide each other (`not_goal_of_hidden`, `not_goalTerminating_of_hidden`,
  `not_goalPermanent_of_hidden`), three fat robots on a line, two units apart,
  block each other's line of sight (`not_goalFat_of_hiddenFat`), two robots at the
  same point collide (`not_goal_of_collision`), and the robots that see each other
  for good but never stop do not meet the goal with termination
  (`movingRun_goal`, `not_goalTerminating_of_moving`);
* the measures behave: the visibility time is a round by which every robot sees
  every other one, and the least such round (`visibilityTime_spec`,
  `visibilityTime_le`, `visibilityTime_eq_zero`); the colour measure is `0` for
  oblivious robots and `c` for robots with a light of `c` colours
  (`colours_oblivious`, `colours_of_light`, `colours_lights`);
* the defaults agree with the survey: every variant records `memory = lights` and
  `visibility = unlimited`, no variant records one of the four axes the family
  fixes itself (`every_variant_has_lights_and_unlimited_visibility`,
  `fixed_axes_are_not_recorded`), and the defaults record nothing on the axes the
  family ignores (`defaultAssumptions_no_ignored_axis`,
  `fixedAssumptions_no_ignored_axis`).

[DiLuna2017Mutual]: https://doi.org/10.1016/j.ic.2016.09.005
[Sharma2015Optimal]: https://doi.org/10.1007/978-3-319-28472-9_15
[Sharma2016Complete]: https://doi.org/10.1007/978-3-319-49259-9_26
[Sharma2017Logarithmic]: https://doi.org/10.1109/IPDPS.2017.51
[Sharma2018Fat]: https://doi.org/10.1145/3154273.3154319
[Sharma2021Constant]: https://doi.org/10.3390/a14020056
[Vaidyanathan2015Log]: https://doi.org/10.1109/IPDPS.2015.52
[Bhagat2024Fat]: https://doi.org/10.1145/3631461.3631544
[Alsaedi2022Fat]: https://doi.org/10.1007/978-3-031-38906-1_2
[Aljohani2018Faults]: https://doi.org/10.15803/ijnc.8.1_32

## Implementation review — 6 Nov 2026

Rows 1, 6, 7, 10, 14, 15, 23 and 24 now have explicit `ClaimT` proofs over their generated models restricted to exactly two robots in `Survey/MutualVisibility/TeamTwo.lean`. The uniformized idle program succeeds from every admitted two-robot start, with one colour; `assembleT_claim_exact_of_solver` supplies the inhabited instance. The remaining teams, and therefore the actual generated all-team statements, remain open. The ASYNC-labelled models use SSYNC execution semantics. These small-team facts do not recover the withdrawn all-team claims.

Examined without a full row proof: rows 2, 16, 17, 25, 29, 31, 34, 35, 38, 40 and 44 need their respective uniform algorithms and, where stated, time bounds; row 5 now states the 12-colour bound; its proof remains open. Rows 3, 8, 11, 18, 26, 36, 41 and 45 need the uniform one-colour impossibility and a solver for non-vacuity. Rows 4, 9, 12, 27 and 37 need both corresponding upper and lower bounds. Row 19 needs a time lower-bound argument plus a uniform solver for non-vacuity; row 20 needs rows 17 and 19. Rows 13, 21, 22, 28, 30, 32, 33, 39, 42, 43, 46 and 47 are `True` placeholders and proving them would not answer their questions. Rows 48–50 were already proved with witnesses.

Targeted build `lake build MobilityMatters.Survey.MutualVisibility.TeamTwo` passed; `lake env lean` on a temporary family-local axiom-check file confirmed that all nine new theorems use only `propext`, `Classical.choice` and `Quot.sound`. No full library build was run.

## The team-two rows — 11 Nov 2026 (fix queue, defect queue item 7: withdrawn)

The eight rows whose status notes "the team-two case is trivial" (`DiLuna2017Mutual_lights_0`,
`DiLuna2017Mutual_lights_ssync_nonrigid_0`, `DiLuna2017Mutual_lights_async_time_0`,
`DiLuna2017Mutual_lights_async_one_axis_0`, `Sharma2015Optimal_lights_ssync_nonrigid_1`,
`Sharma2015Optimal_lights_async_time_1`, `Sharma2015Optimal_lights_async_one_axis_1`,
`Bhagat2019Visibility_fsta_ssync_0`) were queued as a team-class defect.  Checked against the
survey and the sources: the survey records no team precondition (`agents` empty), and the sources
cover every `n` ([DiLuna2017Mutual]'s Shrink treats `n = 2` explicitly).  The generated class of all
teams is faithful; excluding the team of two would weaken the statements.  No generator change;
the rows stay STATED ONLY (one program for every team is needed; the team-two program alone is not
a result).


## Survey batch of 18 Nov 2026: `crash-ssync` moved to mobility faults (coordinator step 2b)

The survey now records `faults = mobility` for the variant `crash-ssync` (a faulty robot keeps
changing its light [Shukla2026BudgetConstrained]).  The plane engine has no mobility fault, so
the variant's model (which read the mobility faults as crash faults with budget 1) is withdrawn:
**NO MODEL** (`scripts/generate_models.py`; `VARIANT_NOTES` of `scripts/formalize.py`), and the
alias `TeamShapes.model_crash_ssync_T` is removed (no row read it).  The statements are unchanged
apart from the assumption list; they are now over an arbitrary `M`.

| # | variant | obligation | kind | statement | goal | status |
|---|---|---|---|---|---|---|
| 44 | `crash-ssync` | `obligation_Shukla2026BudgetConstrained_crash_ssync_0` | result | as before (12 colours, `O(n)` epochs, team class `n ≥ 3`) | — | PROVED (`RowsCrashSsync.obligation_Shukla2026BudgetConstrained_crash_ssync_0_at_model_proof`) — hub task 7034, accepted 24 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: own program (4 colours, 3k + 1 epochs), the printed 12-colour algorithm is NOT STATED; every robot terminates, faulty ones too; `P*` and the remaining budget are in every Look. Earlier: STATED ONLY (bound 24 Dec 2026 to the hand-written `model_crash_ssync`, hub task 6908); the 12-colour program is not proved, and the lower half is row `obligation_lb_DiLuna2017Mutual_crash_ssync_0`; proof submitted 24 Dec 2026 (hub task 7034: `RowsCrashSsync.obligation_Shukla2026BudgetConstrained_crash_ssync_0_at_model_proof`, `MobilityMatters/Survey/MutualVisibility/Rows/CrashSsync.lean`; independent automated review ok; coordinator acceptance pending) |
| 45 | `crash-ssync` | `obligation_lb_DiLuna2017Mutual_crash_ssync_0` | lower bound | as before (uniform `QuestionOnT`, no 1-colour program) | — | PROVED (`Models.cs_lb_row`) — hub task 6908, accepted 24 Dec 2026, Lean a4486ef5a; bound 24 Dec 2026 to the hand-written `model_crash_ssync`. Caveat: own argument through mobility faults; the source's fault-free bound is NOT STATED; rests on the reading that faulty robots terminate too, without it the bound is open here |
| 56 | `crash-ssync` | `obligation_optimal_colours_crash_ssync` | optimality | as before (rows 44 and 45) | — | PROVED (`RowsCrashSsync.obligation_optimal_colours_crash_ssync_at_model_proof`) — hub task 7034, accepted 24 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Caveat: own program (4 colours, 3k + 1 epochs), the printed 12-colour algorithm is NOT STATED; every robot terminates, faulty ones too; `P*` and the remaining budget are in every Look. Earlier: STATED ONLY (bound 24 Dec 2026 to the hand-written `model_crash_ssync`, hub task 6908); the 12-colour program is not proved, and the lower half is row `obligation_lb_DiLuna2017Mutual_crash_ssync_0`; proof submitted 24 Dec 2026 (hub task 7034: `RowsCrashSsync.obligation_optimal_colours_crash_ssync_at_model_proof`, `MobilityMatters/Survey/MutualVisibility/Rows/CrashSsync.lean`; independent automated review ok; coordinator acceptance pending) |

Rows 46 and 47 (open questions, the placeholder `True`) stay VACUOUS.

## Survey batch of 21 Nov 2026: `crash-one-axis` moved to mobility faults (coordinator step 2b, hub task 629)

The survey now records `faults = mobility` for the variant `crash-one-axis`: the crashed robots of
[Poudel2021FaultTolerant] keep updating their lights.  The plane engine has no mobility fault, so
the variant's model (which read the faults as crash faults with budget 1) is withdrawn: **NO MODEL**
(`scripts/generate_models.py`; `VARIANT_NOTES` of `scripts/formalize.py`), and the alias
`TeamShapes.model_crash_one_axis_T` is removed (no row read it).  The statements of rows 40, 41,
42, 43 and 55 are unchanged apart from the assumption list (`faults = mobility`); they are now over
an arbitrary `M` and stay STATED ONLY (rows 40, 41, 55) and VACUOUS (rows 42, 43).

## Audit #289 (25 Nov 2026): `byzantine`, `crash`, `crash-one-axis` against the sources

Hub task 289 (contract and ruling C1-C4 of 23 Nov 2026; independent review ACCEPT WITH FOLLOW-UPS;
coordinator 2b of 25 Nov 2026).  Sources: [Aljohani2018Faults] Theorem 1.1 p.33, §2 p.34,
Theorem 6.1 p.48, §8 p.48; [Poudel2021FaultTolerant] p.117, §6 p.133; [DiLuna2017Mutual] Section 7.

* **byzantine**, rows 48-50: FAITHFUL (Theorem 6.1 p.48: N = 3, one Byzantine robot, SSYNC).
  "Impossible for `n = 3`" for colours and for time is the same impossibility, so the three
  identical statements are correct.  Sanity: `Proofs.byzantine_two_metT`, `Proofs.byzantine_questionT`.
* **crash**, rows 38 and 54: FAITHFUL to Theorem 1.1 p.33, with two weaker readings recorded in
  `model_crash`'s docstring (`MODEL_NOTES`, `scripts/generate_models.py`): collisions with crashed
  robots are not checked (the goal reads `NoCollisionOn S` over the correct robots only; engine
  task #725), and crashes happen only at round boundaries, while the source allows them "at any
  time during the LCM cycle" (§2 p.34).  Row 39 and the time optimality are FAITHFUL (the source
  gives finite time only, §8 p.48; no declaration).  Sanity:
  `CrashSanity.crash_two_metT` (the idle program meets the goal on every admitted instance of
  team two) and `CrashSanity.crash_idle_not_solves` (the idle program fails on an admitted
  collinear team-three run) in `Survey/MutualVisibility/CrashSanity.lean`.  The C3 citation in
  `Claims/MutualVisibility/Crash.lean` is now "p. 33" (it read "p. 3").
* **crash-one-axis**, rows 40-43 and 55: NO MODEL (`faults = mobility`, hub tasks 629/632);
  statements unchanged.  The row 41/55 caveat of #632 stands ("precondition not encoded": the
  bound of [DiLuna2017Mutual] is fault-free, the class is `fun _ => True`).  The row-55 survey
  status tight -> unknown is the user's survey-data decision (C4).
