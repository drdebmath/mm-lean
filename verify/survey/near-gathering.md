# Near-gathering: the status of the family's obligations

The survey's family `near-gathering` (mobile robots in the plane) has **2 variants**,
**4 obligations** and **2 open questions**, all of them recorded in
`MobilityMatters.Formalization.Claims.near_gathering` (generated from
`../MobilityMatters/data/problems/near-gathering.json` by `scripts/formalize.py`).

The **goal** of the family, once, together with its two measures (`time`,
`colours`), its **defaults** and its **instances**, are formalised in
`MobilityMatters/Survey/NearGathering/Goal.lean` (module
`MobilityMatters.Survey.NearGathering.Goal`):

| goal variant | Lean | variants that use it |
|---|---|---|
| near-gathering: no collision ever, and eventually every robot sees all the others | `Goal` | 2 |

The family has **one** goal: both of its variants ask for it, and what differs
between them is the model (the scheduler and the frames), not the goal.

The docstring of `Goal.lean` has the table that says, for each of the two variants,
which Lean component realises each of its assumptions, and which components are
still **PENDING**.

## What the goal layer gives

| Lean declaration | signature | what it is |
|---|---|---|
| `Goal` | `{n : ℕ} → ℝ → (ℕ → Plane.Config n) → Prop` | the goal of the family; it **is** the spec predicate `Specs.NearGathers` (`MobilityMatters/Specs/Plane.lean`, tagged `-- problem: near-gathering`) |
| `Variant` | `inductive Variant` | the two variants of the family: `asyncOneAxis` (the standard one) and `ssyncDisoriented` |
| `Variant.assumptions` | `Variant → Formalization.Assumptions` | the assumptions the survey records for a variant, read off the generated `Claims` |
| `Variant.goal` | `{n : ℕ} → Variant → ℝ → (ℕ → Plane.Config n) → Prop` | the goal **of a variant**: the family's `Goal` in both cases (`Variant.goal_eq`) |
| `VisibilityGraph` | `ℝ → Plane.Config n → SimpleGraph (Fin n)` | the **visibility graph**: two robots are joined by an edge when they are within the visibility radius `V` of each other |
| `Instance` | `structure Instance (n : ℕ)` | an instance: the visibility radius `V > 0`, the **start** (distinct points), and the **connected** visibility graph of the start |
| `Instance.goal` | `Instance n → (ℕ → Plane.Config n) → Prop` | the goal of an instance: the run starts there and the robots near-gather |
| `NearGatheringTime` | `{n : ℕ} → ℝ → (ℕ → Plane.Config n) → (∃ t, ∀ i j, dist (c t i) (c t j) ≤ V) → ℕ` | the survey's measure `time` in **rounds**: the first round at which every robot is within the visibility radius of every other one |
| `Colours` | `{ι : Type*} → System ι → ℕ` | the survey's measure `colours`: the number of colours of the light of each robot, **no colour** for the oblivious robots of this family |
| `diameter` | `{n : ℕ} → Plane.Config n → ℝ` | the **diameter** of a configuration, the `Δ₀` of [Castenow2022Unifying]: the parameter in which the `O(Δ₀²)` bound is written |
| `defaults` | `Formalization.Assumptions` | the **defaults** of the family: the value of every axis that the variants do not fix |
| `standardAssumptions` | `Formalization.Assumptions` | the **standard values**: the assumptions of the standard variant `async-one-axis`, together with the defaults |
| `ExecGoal` | `{n : ℕ} → {sys : Common.System (Fin n)} → … → ℝ → (sys.Pos = Plane.P) → Prop` | the goal, read on an **execution** of the Look–Compute–Move engine whose positions are points of the plane |

### What is proved there

* `goal_iff_noCollision_and_mutualVisibility` — the goal is the two halves the
  survey's statement names: **no collision ever**, and **mutual visibility** at
  some round;
* `goal_iff_eventually` — the goal is the temporal goal of `Common/Goals.lean`
  "at some round, every robot is within the visibility radius of every other one";
* `goal_noCollision`, `goal_mutualVisibility` — the two halves, separately; with
  **limited visibility** the second one says exactly that every robot *sees* all
  the others (`Plane.SeesLimited`);
* `goal_visibilityGraph_complete` — at the end of a near-gathering run the
  **visibility graph is complete**;
* `not_gathers_of_goal`, `not_goal_of_gathers` — near-gathering and gathering
  **exclude each other** (the survey derives the family from `gathering` as a
  relaxation: the robots come close, and they do not meet);
* `nearGatheringTime_spec`, `nearGatheringTime_le` — the time measure is the
  first success, and it is finite for every run that near-gathers
  (`exists_mutualVisibility`);
* `colours_oblivious`, `colours_of_light` — the colour measure;
* `le_diameter` — the diameter bounds every distance;
* `standardAssumptions_agrees` — the standard values of the family are the ones
  the survey records for the standard variant, plus the defaults;
  `standardAssumptions_covers` — the family **ignores no axis** (the
  `ignore_axes` of `near-gathering.json` is the empty list);
* **non-vacuity**: `goal_of_twoRobots` — the goal is met by a trivial instance
  (two robots a unit apart, within the visibility radius), and
  `not_goal_of_threeInARow` — the goal is **not** met by every run (three robots
  in a row, one unit apart, with the ends two units apart, never near-gather when
  the visibility radius is one).  Both are instances of the family:
  `twoRobotsInstance`, `threeInARowInstance`.

All the declarations depend only on `propext`, `Classical.choice` and
`Quot.sound` (`#print axioms`, checked).

## Status

| status | meaning |
|---|---|
| **PENDING model** | the obligation cannot be stated over a concrete model yet, because **no model of the family exists**: the goal and the measures are formalised in `Goal.lean`, but the model of each variant -- the `Formalization.Model` that says which executions count, and what the algorithms are -- does not. |

**The next step for every row** is the same: write
`MobilityMatters/Survey/NearGathering/<Variant>.lean`, with
`model_<variant> : Formalization.Model` assembled from the components of the
variant's axis values (the table in the docstring of `Goal.lean` says which
ones), and then state the obligation there as `stmt_…`, or prove it.

## The obligations

| # | variant | obligation | kind | paper | goal (Lean) | status | note |
|---|---|---|---|---|---|---|---|
| 1 | `async-one-axis` | `obligation_Pagli2015Near_async_one_axis_0` | `Claim` | [Pagli2015Near] | `Goal` | PROVED (`RowsAsyncOneAxis.obligation_Pagli2015Near_async_one_axis_0`), at the hand-written `model_async_one_axis` (bound 24 Dec 2026) — hub task 6836, accepted 24 Dec 2026, commit 89246b780; by Figure 2 of the source with a corrected stop test; Figure 2 as printed is refuted for final termination in `OneAxis/Figure2.lean`; no epoch bound | epochs are counted by the model |
| 2 | `async-one-axis` | `obligation_optimal_colours_async_one_axis` | `ColourComplexityIs` | — | `Goal` | PROVED (`RowsAsyncOneAxis.obligation_optimal_colours_async_one_axis`), at the hand-written `model_async_one_axis` (bound 24 Dec 2026) — hub task 6836, accepted 24 Dec 2026, commit 89246b780; the lower half is trivial at 0 colours | the robots are oblivious |
| 3 | `ssync-disoriented` | `obligation_Castenow2022Unifying_ssync_disoriented_0` | `Claim` | [Castenow2022Unifying] | `Goal` | PROVED (`RowsSsyncDisoriented.obligation_Castenow2022Unifying_ssync_disoriented_0`), at the hand-written `model_ssync_disoriented` (bound 24 Dec 2026) — hub task 6835, accepted 24 Dec 2026, commit 89246b780; Theorem 18 for the protocol GtC, tau = 1/2; restated with the source's bound 27 Dec 2026: O(D0^2) epochs, with a constant of its own; the class of all contracting protocols needs two extra edge bounds | epochs are counted by the model |
| 4 | `ssync-disoriented` | `obligation_optimal_colours_ssync_disoriented` | `ColourComplexityIs` | — | `Goal` | PROVED (`RowsSsyncDisoriented.obligation_optimal_colours_ssync_disoriented`), at the hand-written `model_ssync_disoriented` (bound 24 Dec 2026) — hub task 6835, accepted 24 Dec 2026, commit 89246b780; the lower half is trivial at 0 colours | the robots are oblivious |

### The claims the generator records as text only

Three of the survey's claims for this family are recorded in `Claims.lean` as
**text**, because the model cannot state them:

* the **lower bound** of [Castenow2022Unifying] on the measure `time` of
  `ssync-disoriented`: at least `Ω(Δ₀²)`, with the bottleneck *locality* and
  the precondition "only for `λ`-contracting protocols".  The bound mentions
  `Δ₀`, the **initial diameter**, which the model of the family does not have
  (it knows only the size, the number of edges, the number of agents and the
  degree of the instance).  The goal layer provides the diameter of a
  configuration (`diameter`), but the *model* layer has to say how `Δ₀` enters
  the parameters of the model;
* the **optimality of `time`** for `async-one-axis`: the survey records it as
  *unknown*, so there is nothing to state;
* the **optimality of `time`** for `ssync-disoriented`: the survey records it as
  *tight* "within contracting protocols", a restriction the model cannot state.

## The open questions

These are not obligations: the survey asks for an *optimal* algorithm, and the
generator could not make the question into a claim over a model (the question
names no measure the model can state), so the Lean record is `True` with the
survey's words in the docstring.

| open question (Lean name) | the survey's question | status |
|---|---|---|
| `open_async_one_axis_near_gathering_0` | [Pagli2015Near]: Pagli, Prencipe and Viglietta conjecture that near-gathering is impossible without agreement on one axis | PENDING model |
| `open_ssync_disoriented_near_gathering_0` | [Castenow2022Unifying]: near-gathering in `O(Δ₀)` epochs? | PENDING model |

## What each model still needs

The model of a variant is a `Formalization.Model` whose `assumptions` are the
variant's own (`Claims.near_gathering.assumptions_<variant>`), whose `goal` and
`Solves` are the goal of `Goal.lean` (`Goal`, read on an execution through
`ExecGoal`), and whose `time` and `colours` are the measures of `Goal.lean`
(`NearGatheringTime` and `Colours`).  What is missing, per variant, is:

| variant | the missing component | it will come from |
|---|---|---|
| `async-one-axis` | the model of the variant itself; the **epoch measure** of the asynchronous scheduler, without which the "finite" bound of [Pagli2015Near] cannot be read as a number of epochs; and the **termination detection** that [Pagli2015Near] also proves -- the survey's statement does not ask for it, so it is not part of the goal, but a model that wants to state the result faithfully needs a way to say that the robots *know* that they have succeeded | the epoch measure: `MobilityMatters/Common/Goals.lean` (PENDING, next to `FirstTime` and `StopTime`) and the epoch index of an execution: `MobilityMatters/Plane/LCM.lean` (PENDING); the model: `MobilityMatters/Survey/NearGathering/AsyncOneAxis.lean` (PENDING) |
| `ssync-disoriented` | the model of the variant itself; the **epoch measure** again, since the bound of [Castenow2022Unifying] is in epochs; and the **two radii** of that paper -- the *connectivity* range `V` and the *viewing* range `V + τ`, with `0 < τ ≤ 2V/3` -- which the single value `limited` of the `visibility` axis has to carry | as above; the model: `MobilityMatters/Survey/NearGathering/SsyncDisoriented.lean` (PENDING) |

The **assembler of the plane** -- `assemble : <axis values> → Formalization.Model`
in `MobilityMatters/Assemble/Plane.lean` -- is PENDING as well: the only
assembler that exists is `MobilityMatters/Assemble/Search.lean`.

## The preconditions the papers assume and the survey does not

These are **preconditions** of the results, not part of the model; the model
layer records them as hypotheses of the corresponding obligation.

* [Pagli2015Near] (their §2): the **initial strong distance graph** -- the
  graph of the pairs at distance at most `D = V - σ`, for a small `σ > 0` --
  must be connected (their Assumption 1); the robots start at **distinct**
  points; **no robot is moving** at time `0`; the moves are **non-rigid** with a
  minimum distance `δ > 0` unknown to the robots; and the robots know `V`, `D`
  and the target radius `ε`.
* [Castenow2022Unifying] (their §2, "Problem Statements"): the goal is *weaker*
  than the survey's reading -- it asks for `diam(t₀) ≤ c_ng · V` with
  `c_ng ≤ 1/2` -- and it adds two things the survey does not ask for: the
  robots **stop** (`p_i(t') = p_i(t₀)` for all `t' ≥ t₀`) and they **know** that
  they have succeeded, in the same round or within one epoch.  The lower bound
  holds only for the **λ-contracting** protocols.
* The **connected start** that the survey's statement puts on the instances is
  in `Instance.start_connected`; the stronger "initial strong distance graph"
  of [Pagli2015Near] is a precondition of their result, not of the family.

## Notes for the main session

* **Count.** `Claims.near_gathering` contains **4** obligations (2 results and
  2 optimality claims) and 2 open questions; the lower bound of
  [Castenow2022Unifying] and the two optimality claims on `time` are recorded as
  text only (see above).  The row of `verify/survey/STATUS.md` for this family
  says "2 variants, 4 obligations", and the table above agrees with it and with
  the generated file (`Claims.lean`), which is the one the obligations are taken
  from.
* **The module is not imported by `MobilityMatters.lean`** (that file is not
  this worker's to edit), so the progress page will show the goal file as
  *written* but not yet *in the library*.  It does compile on its own:
  `lake build MobilityMatters.Survey.NearGathering.Goal`.
* **The goal layer does not depend on `MobilityMatters/Plane/LCM.lean`** (the
  plane's Look–Compute–Move system), so that it stays the goal layer alone; the
  model layer instantiates `ExecGoal` with the plane's own system.  (The plane
  file is being edited at the moment, and it does not compile in its present
  state, which is why the dependency was dropped.)
* **The next step for this family** is the model layer: one
  `MobilityMatters/Survey/NearGathering/<Variant>.lean` per variant, with
  `model_<variant> : Formalization.Model`,
  `assumptions := Claims.near_gathering.assumptions_<variant>`, and the
  `Solves` predicate reading the goal of this file.

## References

* [Pagli2015Near] Getting close without touching: near-gathering for autonomous
  mobile robots. Distributed Computing 28(5):333–349 (SIROCCO 2012);
  arXiv:1505.07168.
* [Castenow2022Unifying] A unifying approach to efficient (near)-gathering of
  disoriented robots with limited visibility. OPODIS 2022 (LIPIcs 253), 15:1–15:25;
  arXiv:2206.07567.

## Rows added 6 Nov 2026

| Obligation | Variant | Statement in words | Status |
|---|---|---|---|
| `obligation_Castenow2022Unifying_ssync_disoriented_0` | `ssync-disoriented` | The survey records near gathering [Castenow2022Unifying] with 0 colours, $O(\Delta_0^2)$ time. | PROVED (`RowsSsyncDisoriented.obligation_Castenow2022Unifying_ssync_disoriented_0`), at the hand-written `model_ssync_disoriented` (bound 24 Dec 2026) — hub task 6835, accepted 24 Dec 2026, commit 89246b780; Theorem 18 for the protocol GtC, tau = 1/2; restated with the source's bound 27 Dec 2026: O(D0^2) epochs, with a constant of its own; the class of all contracting protocols needs two extra edge bounds |
| `obligation_Pagli2015Near_async_one_axis_0` | `async-one-axis` | The survey records near gathering [Pagli2015Near] with 0 colours, finite time. | PROVED (`RowsAsyncOneAxis.obligation_Pagli2015Near_async_one_axis_0`), at the hand-written `model_async_one_axis` (bound 24 Dec 2026) — hub task 6836, accepted 24 Dec 2026, commit 89246b780; by Figure 2 of the source with a corrected stop test; Figure 2 as printed is refuted for final termination in `OneAxis/Figure2.lean`; no epoch bound |
| `obligation_optimal_colours_async_one_axis` | `async-one-axis` | the measure `colours` of the variant "ASYNC, limited visibility, one common axis" is tight. No colours. | PROVED (`RowsAsyncOneAxis.obligation_optimal_colours_async_one_axis`), at the hand-written `model_async_one_axis` (bound 24 Dec 2026) — hub task 6836, accepted 24 Dec 2026, commit 89246b780; the lower half is trivial at 0 colours |
| `obligation_optimal_colours_ssync_disoriented` | `ssync-disoriented` | the measure `colours` of the variant "SSYNC, limited visibility, disoriented" is tight. No colours. | PROVED (`RowsSsyncDisoriented.obligation_optimal_colours_ssync_disoriented`), at the hand-written `model_ssync_disoriented` (bound 24 Dec 2026) — hub task 6835, accepted 24 Dec 2026, commit 89246b780; the lower half is trivial at 0 colours |
| `open_async_one_axis_near_gathering_0` | `async-one-axis` | Pagli, Prencipe and Viglietta conjecture that near-gathering is impossible without agreement on one axis. | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |
| `open_ssync_disoriented_near_gathering_0` | `ssync-disoriented` | Near-gathering in $O(\Delta_0)$ epochs? | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |
