# `convergence` — the goal layer, and the status of the family's obligations

**Family:** `convergence` — 3 variants, 9 obligations
(`data/problems/convergence.json`; the obligations are the
`Claims.convergence.obligation_…` definitions of
`MobilityMatters/Formalization/Claims.lean`, namespace `convergence`).
The survey records three further **optimality claims** — the optimality of `time` —
whose status is *unknown*; the generator states no proposition for them, and they are
listed after the table.
**Goal layer:** `MobilityMatters/Survey/Convergence/Goal.lean`
(module `MobilityMatters.Survey.Convergence.Goal`).

**Status of this file:** the *goal* of the family and its *measures* are now fixed in
Lean, once, with the readings the variants need; the *models* of the variants, and
therefore every obligation, are still missing.

---

## 1. What the goal layer gives

The family has **one** goal, read in three ways, one per variant of the family.  The
readings are in `MobilityMatters/Survey/Convergence/Goal.lean`:

| Lean declaration | signature | the reading |
|---|---|---|
| `Goal` | `{n : ℕ} → (ℕ → Plane.Config n) → Prop` | the robots get arbitrarily close to one common limit point; this is `Specs.Converges`, the specification tagged `-- problem: convergence` |
| `GoalAsync` | `{n : ℕ} → (ℕ → Plane.Config n) → Prop` | the same — the reading of the standard variant "ASYNC, unlimited visibility" |
| `GoalLimitedAsync` | `{n : ℕ} → (ℕ → Plane.Config n) → Prop` | the same — the reading of the variant "Limited visibility, asynchronous" |
| `GoalLimitedSsync` | `{n : ℕ} → ℝ → (ℕ → Plane.Config n) → Prop` | every **group** of the visibility graph of the *initial* configuration converges to a point of its own — the reading of the variant "Limited visibility, SSYNC, rigid moves" ([Ando1999Convergence], Theorem 1) |

with the supporting definitions `ConvergesAt` (the goal for a run of entities at
points of any metric space), `SameGroup` (the connected components of the visibility
graph, as the reflexive–transitive closure of `Plane.SeesLimited`), `GroupConverges`
(the convergence of one group) and `MutuallyClose` (the robots within `ε` of each
other — the *other* half of the survey's statement of the family).

The goal is also read on the runs that the Look–Compute–Move engine of
`Common/Round.lean` produces: `execPositions` is the run of an execution (the
positions of the entities, round by round), and

| Lean declaration | signature | the reading |
|---|---|---|
| `ExecConverges` | `{ι} → {sys : Common.System ι} → {S} → {alg : Common.Algorithm sys S} → Execution sys alg → [MetricSpace sys.Pos] → Prop` | the goal of the family, read on an **execution** of a Look–Compute–Move system whose positions lie in a metric space |

The **measures** of the family:

| Lean declaration | signature | the measure |
|---|---|---|
| `ClosingTime` | `{n : ℕ} → (c : ℕ → Plane.Config n) → (ε : ℝ) → (∃ t, MutuallyClose (c t) ε) → ℕ` | the survey's `time`: the first round at which the robots are within distance `ε` of each other (rounds, for FSYNC and SSYNC) |
| `ConvergenceTime` | `{n : ℕ} → (c : ℕ → Plane.Config n) → (p : Plane.P) → (ε : ℝ) → (∃ t, ∀ i, dist (c t i) p < ε) → ℕ` | the same measure read on the limit point `p` that the goal names |
| `Colours` | `{L : Type} → [Fintype L] → ℕ` | the survey's `colours`: the number of colours of the light of each robot — `Common.colours` of `Common/Memory.lean`; the survey counts **no** colour for the oblivious robots of this family |

The **defaults** of the family: `defaultAssumptions` (the survey's `standard` values,
those of the variant `async`, together with the value of each axis that no variant
records) and `ignoredAxes` (the family ignores no axis — `ignore_axes` is empty in the
JSON).

### What is proved there

* `goal_iff_convergesAt` — the goal of the family is the goal of the generic engine
  `Common/Round.lean` produces, read on the run of a metric space;
* `goalAsync_iff`, `goalLimitedAsync_iff`, `goals_agree` — the three variants ask
  for the same goal: what changes from one variant to the next is what the robots
  *may do* (what they see, when they are activated, how far they move), not what they
  *must achieve*;
* `goal_imp_goalLimitedSsync` — **point convergence implies component-wise
  convergence**: if all the robots converge to one limit point, every group of them
  converges to that point;
* `goalLimitedSsync_imp_goal` — **component-wise convergence implies point
  convergence when there is only one group**: if the visibility graph of the initial
  configuration is connected, all the robots converge to one and the same point;
* `goal_mutuallyClose`, `exists_mutuallyClose` — the survey's statement has two
  readings ("all robots stay within distance `ε` of each other (equivalently, of a
  common limit point)"), and the first follows from the second;
* `closingTime_spec`, `closingTime_le`, `closingTime_eq_zero`, `closingTime_mono`,
  `closingTime_le_convergenceTime`, `convergenceTime_spec`, `convergenceTime_le` —
  the time measures are times of first success, they are least, they are monotone in
  the accuracy demanded, and the two measures are related;
* `colours_oblivious` — the robots of the family are **oblivious**: their light is the
  unit type;
* `defaultAssumptions_agrees`, `variantAssumptions_agree` — the defaults and the
  assumptions the survey records for the three variants agree
  (`Claims.convergence.assumptions_*`);
* **non-vacuity, for every goal**: `goal_of_togetherRun`, `goal_of_const`,
  `goalAsync_of_togetherRun`, `goalLimitedAsync_of_togetherRun`,
  `goalLimitedSsync_of_togetherRun` (each goal is met by a trivial instance — all the
  robots at one point), and `not_goal_swapRun`, `not_goalAsync_swapRun`,
  `not_goalLimitedAsync_swapRun`, `not_goalLimitedSsync_swapRun` (no goal is met by
  every run: two robots that swap their places are one unit apart from the second
  round on, and so never come together);
* `toyExec_not_converges` — the goal is not met by every **execution** of the
  Look–Compute–Move engine either: the two robots of the toy execution walk to the
  right for ever.

All the declarations depend only on `propext`, `Classical.choice` and `Quot.sound`
(`#print axioms`, checked).

### What the goal layer does **not** give

* the **model of each variant** — `MobilityMatters/Survey/Convergence/<Variant>.lean`,
  one per variant, with `model_<variant> : Formalization.Model` — is **PENDING**;
* the **epoch measure** of the asynchronous scheduler (the standard variant of the
  family is the asynchronous one) is **PENDING** (`MobilityMatters/Common/Goals.lean`,
  next to `FirstTime` and `StopTime`; the goal layer does not define an epoch index of
  its own);
* the **converse** of `goal_mutuallyClose` — the equivalence of the two readings of the
  survey's statement, by compactness of the plane (Bolzano–Weierstrass) — is
  **PENDING** (`MobilityMatters/Specs/Plane.lean`, next to `Specs.Converges`);
* the **Look–Compute–Move system of the plane** is `Plane.planeSystem`
  (`MobilityMatters/Plane/LCM.lean`); the goal layer does **not** depend on it, so
  that it stays the goal layer alone: it reads the run of the generic engine
  (`execPositions`, `ExecConverges`) and the components of the plane
  (`Plane/Robots.lean`), and the model layer instantiates `ExecConverges` with the
  plane's own system.

---

## 2. The obligations, one row each

**PENDING model** means: the obligation is recorded in `Claims.convergence` over the
generic model interface, but the model of its variant does not exist yet, so the
obligation cannot be discharged.  The survey's own words are in the docstring of the
obligation.

| # | variant | obligation (`Claims.convergence.…`) | what the survey records | goal in Lean | status |
|---|---|---|---|---|---|
| 1 | `async` | `obligation_Cohen2005Gravitational_async_0` | result (best) [Cohen2005Gravitational]: the centre-of-gravity algorithm makes oblivious robots converge in ASYNC with unlimited visibility, for any `n`; time `finite`, colours `0` | `GoalAsync`, `Colours` | PENDING model |
| 2 | `async` | `obligation_optimal_colours_async` | optimality of `colours`: **tight**, `0` (oblivious robots have no light) | `GoalAsync`, `Colours` | PENDING model |
| 3 | `limited-ssync` | `obligation_Ando1999Convergence_limited_ssync_0` | result (best) [Ando1999Convergence]: with limited visibility, semi-synchronous oblivious robots with rigid moves converge **within each connected component of the visibility graph**; time `finite`, colours `0` | `GoalLimitedSsync`, `Colours` | PROVED (`RowsLimitedSsyncAndo.obligation_Ando1999Convergence_limited_ssync_0`) over the hand-written model `model_limited_ssync` (hub task 370; own rule, halfway to the centre of the smallest enclosing circle of the robots seen; the paper's step min(GOAL, LIMIT, sigma), pp. 820-821, is not formalised; frames re-chosen at every activation; finite time = solvability, no rate) — hub task 6474, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: PENDING model |
| 4 | `limited-ssync` | `obligation_optimal_colours_limited_ssync` | optimality of `colours`: **tight**, `0` | `GoalLimitedSsync`, `Colours` | PROVED (`RowsLimitedSsyncAndo.obligation_optimal_colours_limited_ssync`) over the hand-written model `model_limited_ssync` (hub task 370; lower half trivial) — hub task 6474, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: PENDING model |
| 5 | `limited-async` | `obligation_Katreniak2011Convergence_limited_async_0` | result (introductory) [Katreniak2011Convergence]: point convergence with limited visibility under **1-ASYNC**; time `finite`, colours `0` | `GoalLimitedAsync`, `Colours` | NOT STATED (hub task 189, ruling of 19 Nov 2026; withdrawn, `RESULT_NOT_STATED`): the engine has no k-ASYNC scheduler (PE5; the omitted axis reads as full ASYNC) and no connected start ([Katreniak2011Convergence] p.128, [Kirkpatrick2024Separating] §2.4 p.10; a disconnected start refutes the row); over full ASYNC the row is [Kirkpatrick2024Separating] §8 Q2 (open). Restated over a k-ASYNC model (planned follow-ups of #189). |
| 6 | `limited-async` | `obligation_Kirkpatrick2024Separating_limited_async_1` | result (best) [Kirkpatrick2024Separating]: point convergence with limited visibility under **k-ASYNC**, for any fixed bound `k` on the asynchrony; time `finite`, colours `0` | `GoalLimitedAsync`, `Colours` | NOT STATED (hub task 189, ruling of 19 Nov 2026; withdrawn, `RESULT_NOT_STATED`): the engine has no k-ASYNC scheduler (PE5; the omitted axis reads as full ASYNC) and no connected start ([Katreniak2011Convergence] p.128, [Kirkpatrick2024Separating] §2.4 p.10; a disconnected start refutes the row); over full ASYNC the row is [Kirkpatrick2024Separating] §8 Q2 (open). Restated over a k-ASYNC model (planned follow-ups of #189). |
| 7 | `limited-async` | `obligation_optimal_colours_limited_async` | optimality of `colours`: **tight**, `0` | `GoalLimitedAsync`, `Colours` | NOT STATED (hub task 189, ruling of 19 Nov 2026; withdrawn, `RESULT_NOT_STATED`): the engine has no k-ASYNC scheduler (PE5; the omitted axis reads as full ASYNC) and no connected start ([Katreniak2011Convergence] p.128, [Kirkpatrick2024Separating] §2.4 p.10; a disconnected start refutes the row); over full ASYNC the row is [Kirkpatrick2024Separating] §8 Q2 (open). Restated over a k-ASYNC model (planned follow-ups of #189). |
| 8 | `limited-async` | `open_limited_async_convergence_0` | open question [Kirkpatrick2024Separating]: is point convergence with limited visibility solvable in full ASYNC, without perception or motion errors? | `GoalLimitedAsync` | PENDING model |
| 9 | `limited-async` | `open_limited_async_convergence_1` | open question [Kirkpatrick2024Separating]: is there a problem that separates k-ASYNC from SSYNC? | `GoalLimitedAsync` | PENDING model |

### The three optimality claims on `time` (text only in the generated claims)

For each of the three variants the survey records the optimality of the measure `time`
as **unknown** — "See the notes for convergence-time results" for `async`, "Time not
analysed here" for `limited-ssync`, "Full ASYNC is open" for `limited-async` — so the
generator states no proposition for them.  They are **PENDING model** as well: only
the round measure (`ClosingTime`) of the time measure is in place, the epoch measure
is still missing, and the goal layer says nothing about the *rate* at which a
converging run converges.

### The preconditions of the results

The preconditions the survey attaches to the results are **not** part of the model
(they are hypotheses of the obligation):

* [Cohen2005Gravitational]: the centre-of-gravity algorithm; the survey notes that it
  "also tolerates crash faults (the exact bound on `f` was not checked)";
* [Ando1999Convergence]: "each connected component of the initial visibility graph
  converges to its own point", "each move reaches its computed destination, at most a
  small constant away", "`V` known (the algorithm keeps visible robots within distance
  `V`)";
* [Katreniak2011Convergence]: "1-ASYNC";
* [Kirkpatrick2024Separating]: "k-ASYNC for any fixed bound on the asynchrony"; the
  survey also notes that the paper "shows that cohesive convergence is impossible in
  ASYNC for hull-diminishing or coherent algorithms when perception has errors".

---

## 3. The assumptions of each variant, and where they are realised

The full table is in the docstring of
`MobilityMatters/Survey/Convergence/Goal.lean`: for each of the three variants it
gives the assumptions the JSON records and the Lean component of each — `Plane.
PointConfig` (body), `Plane.SeesLimited` / `Plane.SeesUnlimited` (visibility),
`Plane.SeesTransparent` (opacity), `Plane.PlaneNoFaults` (faults), `Schedule.IsAsync` /
`Schedule.IsSSync` (scheduler), `Plane.OBLOT` (memory), `Plane.NoAgreement` (frames),
`Plane.RigidMove` / `Plane.NonRigidMove` (movement), `Common.Multiplicity.none`
(multiplicity), `Plane.DeterministicCompute` (algorithm), `Plane.AnonymousRobots`
(identifiers) — and names the layer that has to write what is still missing.  The axes
that **no** variant of the family records — the memory, the frames, the movement of the
variants that do not fix it, the multiplicity detection, the algorithm and the
identifiers — are the **defaults** of the family (`defaultAssumptions`), each at the
level-0 value of its axis, and they are listed there as well.  The JSON records only
the axes that a variant fixes: the **scheduler** of `async` and `limited-async`, and
the **visibility** of `limited-ssync` and `limited-async`, come from the *title* of the
variant and from the paper it cites.

---

## 4. Notes for the main session

* **Count.** `Claims.convergence` contains **9** propositions: 4 results (one per
  result of the survey), 3 optimality claims on `colours`, and 2 open questions (which
  the generator states as text only, since they name no measure).  The three
  optimality claims on `time`, whose status is *unknown*, are recorded as text only
  as well.
* **The module is not imported by `MobilityMatters.lean`** (that file is not this
  worker's to edit), so the progress page will show the goal file as *written* but not
  yet *in the library*.
* **One goal, three readings.**  The variant `limited-ssync` is the only one whose
  goal differs from the goal of the family: with limited visibility the robots fall
  apart into groups, and each group converges to a point of its own
  ([Ando1999Convergence], Theorem 1).  The two readings are related in Lean
  (`goal_imp_goalLimitedSsync`, `goalLimitedSsync_imp_goal`), so the model layer may
  use either one.
* **The next step for this family** is the model layer: one
  `MobilityMatters/Survey/Convergence/<Variant>.lean` per variant, with
  `model_<variant> : Formalization.Model`,
  `assumptions := Claims.convergence.assumptions_<variant>`, and the `Solves`
  predicate reading the goal of this file.  The epoch measure of the asynchronous
  scheduler has to be written in `MobilityMatters/Common/Goals.lean` first.

## Rows added 6 Nov 2026

| Obligation | Variant | Statement in words | Status |
|---|---|---|---|
| `obligation_Ando1999Convergence_limited_ssync_0` | `limited-ssync` | The survey records convergence [Ando1999Convergence] with 0 colours, finite time. | PROVED (`RowsLimitedSsyncAndo.obligation_Ando1999Convergence_limited_ssync_0`) over the hand-written model `model_limited_ssync` (hub task 370; own rule, halfway to the centre of the smallest enclosing circle of the robots seen; the paper's step min(GOAL, LIMIT, sigma), pp. 820-821, is not formalised; frames re-chosen at every activation; finite time = solvability, no rate) — hub task 6474, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — no proof found for the generated obligation. |
| `obligation_Cohen2005Gravitational_async_0` | `async` | The survey records convergence [Cohen2005Gravitational] with 0 colours, finite time. | PROVED (`GravitationalAsync.obligation_Cohen2005Gravitational_async_0`) — hub task 136, accepted 18 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — no proof found for the generated obligation. |
| `obligation_Katreniak2011Convergence_limited_async_0` | `limited-async` | The survey records convergence [Katreniak2011Convergence] with 0 colours, finite time. | NOT STATED (hub task 189, ruling of 19 Nov 2026; withdrawn, `RESULT_NOT_STATED`): the engine has no k-ASYNC scheduler (PE5; the omitted axis reads as full ASYNC) and no connected start ([Katreniak2011Convergence] p.128, [Kirkpatrick2024Separating] §2.4 p.10; a disconnected start refutes the row); over full ASYNC the row is [Kirkpatrick2024Separating] §8 Q2 (open). Restated over a k-ASYNC model (planned follow-ups of #189). |
| `obligation_Kirkpatrick2024Separating_limited_async_1` | `limited-async` | The survey records convergence [Kirkpatrick2024Separating] with 0 colours, finite time. | NOT STATED (hub task 189, ruling of 19 Nov 2026; withdrawn, `RESULT_NOT_STATED`): the engine has no k-ASYNC scheduler (PE5; the omitted axis reads as full ASYNC) and no connected start ([Katreniak2011Convergence] p.128, [Kirkpatrick2024Separating] §2.4 p.10; a disconnected start refutes the row); over full ASYNC the row is [Kirkpatrick2024Separating] §8 Q2 (open). Restated over a k-ASYNC model (planned follow-ups of #189). |
| `obligation_optimal_colours_async` | `async` | the measure `colours` of the variant "ASYNC, unlimited visibility" is tight. No colours. | PROVED (`GravitationalAsync.obligation_optimal_colours_async`) — hub task 136, accepted 18 Nov 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — no proof found for the generated obligation. |
| `obligation_optimal_colours_limited_async` | `limited-async` | the measure `colours` of the variant "Limited visibility, asynchronous" is tight. No colours. | NOT STATED (hub task 189, ruling of 19 Nov 2026; withdrawn, `RESULT_NOT_STATED`): the engine has no k-ASYNC scheduler (PE5; the omitted axis reads as full ASYNC) and no connected start ([Katreniak2011Convergence] p.128, [Kirkpatrick2024Separating] §2.4 p.10; a disconnected start refutes the row); over full ASYNC the row is [Kirkpatrick2024Separating] §8 Q2 (open). Restated over a k-ASYNC model (planned follow-ups of #189). |
| `obligation_optimal_colours_limited_ssync` | `limited-ssync` | the measure `colours` of the variant "Limited visibility, SSYNC, rigid moves" is tight. No colours. | PROVED (`RowsLimitedSsyncAndo.obligation_optimal_colours_limited_ssync`) over the hand-written model `model_limited_ssync` (hub task 370; lower half trivial) — hub task 6474, accepted 23 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — no proof found for the generated obligation. |
| `open_limited_async_convergence_0` | `limited-async` | Is point convergence with limited visibility solvable in full ASYNC, without perception or motion errors? [Kirkpatrick2024Separating] | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |
| `open_limited_async_convergence_1` | `limited-async` | Is there a problem that separates k-ASYNC from SSYNC? [Kirkpatrick2024Separating] | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |

## Audit #189: `async`, `limited-async`, `limited-ssync` (19 Nov 2026)

R1/R2 (`async`) FAITHFUL (R1 PROVED, task 136). The `limited-async` rows of
[Katreniak2011Convergence] Thm 7 p.135 (1-bounded asynchrony) and [Kirkpatrick2024Separating]
(k-ASYNC for every fixed k, §2.3.1 p.10) and the colours optimality are NOT STATED: the plane engine
has no k-ASYNC scheduler (engine finding PE5) and the family's start is `True` while both sources
assume a connected start; over full ASYNC the question is [Kirkpatrick2024Separating] §8 Q2 (open).
The variant stays without a model (`PLANE_SKIP`: "k-ASYNC scheduler and connected start needed").
The open rows are text only; `limited-ssync` R9/R10 FAITHFUL and STATED ONLY (no limited-ssync model;
V known, [Ando1999Convergence] pp.820-821). Goal.lean's module text was corrected (C7). Follow-ups:
k-ASYNC scheduler (C1), connected start for convergence (C2), per-group goal and limited-ssync
model (C3/C4), obligation docstrings printing `assumes` (C6), `exists_admitted_eventRun` (PE6).
Survey-data batch: the [Kirkpatrick2024Separating] arXiv source (C8).
