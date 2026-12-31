# `ring-deployment` — the goal layer, and the status of the family's obligations

**Family:** `ring-deployment` — 1 variant (`oriented`), 3 obligations
(`data/problems/ring-deployment.json`; the obligations are the
`Claims.ring_deployment.obligation_…` definitions of
`MobilityMatters/Formalization/Claims.lean`, namespace `ring_deployment`).
**Goal layer:** `MobilityMatters/Survey/RingDeployment/Goal.lean`
(module `MobilityMatters.Survey.RingDeployment.Goal`).

**Status of this file:** the *goal* of the family and its *measures* are fixed in
Lean, once, in the two readings the survey needs, and the *model* of the variant
exists (`MobilityMatters/Survey/RingDeployment/Models.lean`, `model_oriented`, with
the check `model_oriented_assumptions` that its assumptions are the ones the survey
records).  **None of the three obligations is discharged**: the model of the variant
cannot host them, and the reason is proved in
`MobilityMatters/Survey/RingDeployment/Proofs.lean`
(`no_deployment_of_two_or_more`): the *Look* of the circle does not tell a robot its
own position, so every admissible program of the model makes the **whole team**
translate rigidly when the adversary activates everybody, and the deployment of **two
robots or more** is therefore **impossible** in the model.  The only teams that meet
the goal of the model are the degenerate ones (at most one robot), so the generated
obligations are provable over the model only through a vacuous witness, and they are
**not** recorded as discharges.  All three rows read `STATED ONLY`.

**6 Nov 2026 — the team comes from the instance (lane L6 of
`proof/team-from-instance-plan.md`; item 9 of `proof/next-targets-2026-11-06.md`).**
`model_oriented` is now
`(Assemble.RingDeploymentTeam.assembleT axes_oriented goal_oriented).excluding startDistinct`
(`scripts/generate_models.py`, `RING_DEPLOYMENT_TEAM_FAMILIES`; the theorem
`model_oriented_teamAt`):

* **the team in the instance** (`CircleTeamInstance`: `L`, the team `k ≥ 1`, its start), and
  **one rule** for every team (`CircleUniformProgram`), run by the team of the instance through
  `Model.teamFromInstance` and told `k` (`Knowledge.team`): with `L` it knows `d = L/k`, the
  precondition of Theorem 2;
* **self-position sensing repaired**: the robot locates the others **in its own frame**
  (`circleSystemRel`: the set of the points `c j − c i`, so the robot stands at `0`;
  [Flocchini2008Deployment] §2 "in its own coordinate system"); the view is a set, as the
  multiplicity axis `none` asks, so it shows neither indices nor the team;
* **the one-robot degenerate witness is excluded** from the rows: a row asks for one rule for
  every team, and the rule that never moves meets only the sub-family `exact 1`
  (`Proofs.claimT_team_one`, not booked);
* **the source exclusion** `startDistinct` (§3: "We assume that initially no two sensors are
  placed at the same location"): from a start with every robot on one point the robots that
  are activated together never separate, so the claim needs it.

The generated rows (`scripts/formalize.py`, `ring_deployment_team_shape`) are
`ClaimT M Bound.finite (atMost 0) …` (row 1), `QuestionT M Bound.finite …` (row 2, with a
note that its precondition, the unoriented ring, is not a value of the variant) and
`ColourComplexityIsT M 0 Bound.finite` (row 3).  Rows 1 and 3 are now **faithful** statements
of the survey's claims; none is discharged (the protocol *Uniform Known* and its ASYNC proof
are not formalised), so every row stays STATED ONLY.  The legacy diagnosis below
(`no_deployment_of_two_or_more`, the blind *Look*) is kept, over the legacy model
`Proofs.legacy_oriented`.  Counts: before **0 PROVED, 1 VACUOUS, 3 STATED ONLY**; after the
same (no status change).

**Axis repairs not done** (listed, not small): the **unoriented** ring (`frames = none`, the
lower bound of row 2, Theorem 1) needs a second variant or a frames axis and an engine with
mirrored frames; the **non-rigid** moves (`movement = non-rigid`) are not in `circleSystemRel`
(a move travels its full distance); the visibility `2d` of Theorem 2 is not modelled (the
variant records unlimited visibility); the time is not measured (the model's time is `0`).

**Status line.**

* `PROVED` -- the obligation is proved over a model of its variant in which **some
  algorithm meets the goal in every instance**: the proof is not vacuous.
* `PROVED (VACUOUS)` -- the obligation is proved over the model of its variant, but
  only because **no** algorithm meets the goal in every instance of that model.
* `PROVED (WEAKENED)` -- the generated obligation is proved, and the generated
  statement is **weaker** than the survey's claim.
* `NEGATION PROVED` -- the question is answered, in the negative.
* `STATED ONLY` -- the obligation is stated over the model of its variant, and nothing
  is proved about it: the model cannot settle it.
* `PENDING model` -- there is **no model** for the variant.  No row of this family
  carries this status: the model of the variant exists.
* A refutation that comes from the *shape* of a model is **not** a result about the
  survey: the shape of the model of this family (its blind *Look*) refutes the claim
  of the survey, and the row stays `STATED ONLY`.

---

## 1. What the goal layer gives

The family has **one** goal, read in two ways: the **exact** uniform deployment, which
is the specification of the family, and the **ε-approximate** one, which the same
paper obtains when the robots do **not** know `d`.

| Lean declaration | signature | the reading |
|---|---|---|
| `Goal` | `{n : ℕ} → (L : ℝ) → (ℕ → Fin n → AddCircle L) → Prop` | **exact uniform deployment**: the robots stop at positions equally spaced by `d = L/n`, one robot at each — this is `Specs.DeploysUniformly`, the specification tagged `-- problem: ring-deployment` |
| `GoalApprox` | `{n : ℕ} → (L : ℝ) → (ε : ℝ) → [Fact (0 < L)] → (ℕ → Fin n → AddCircle L) → Prop` | **ε-approximate uniform deployment**: the robots stop in a configuration in which every **gap** is within `ε` of `d` ([Flocchini2008Deployment], Abstract) |

with the supporting definitions of the geometry of the ring:

| Lean declaration | signature | what it is |
|---|---|---|
| `Clockwise` | `(L : ℝ) → [Fact (0 < L)] → AddCircle L → AddCircle L → ℝ` | the **clockwise arc** from one point of the ring to another — the orientation that the `frames = chirality` of the variant gives to the ring |
| `Gap` | `{n : ℕ} → (L : ℝ) → [Fact (0 < L)] → (Fin n → AddCircle L) → Fin n → ℝ` | the **gap** of a robot: the distance along the ring to its clockwise neighbour |
| `uniformPos` | `{n : ℕ} → (L : ℝ) → (x₀ : AddCircle L) → Fin n → AddCircle L` | the position of the robot `i` in a uniform deployment |
| `steps` | `(n : ℕ) → Fin n → Fin n → ℕ` | the number of **steps clockwise** from one robot to another |
| `nextIdx` | `(n : ℕ) → 0 < n → Fin n → Fin n` | the next robot clockwise |
| `inf'_le_of_mem` | `{α} → {β} → [SemilatticeInf α] → {s : Finset β} → s.Nonempty → (β → α) → {b : β} → b ∈ s → s.inf' … f ≤ f b` | the infimum over the other robots, used for the gap |

The goal is also read on the runs that the Look–Compute–Move engine of
`Common/Round.lean` produces: `positions` is the run of an execution (the positions of
the entities, round by round), and

| Lean declaration | signature | the reading |
|---|---|---|
| `ExecutionGoal` | `{n : ℕ} → {sys : Common.System (Fin n)} → {S} → {alg : Common.Algorithm sys S} → Execution sys alg → (L : ℝ) → (sys.Pos = AddCircle L) → Prop` | the goal of the family, read on an **execution** of a Look–Compute–Move system whose positions are points of the ring of length `L` |

The **measures** of the family (`ring-deployment.json`, `measures`):

| Lean declaration | signature | the measure |
|---|---|---|
| `DeploymentTime` | `{n : ℕ} → (L : ℝ) → (c : ℕ → Fin n → AddCircle L) → (∃ t, IsUniform L (c t)) → ℕ` | the survey's `time`: the first round at which the robots are uniformly deployed (rounds, for FSYNC and SSYNC) |
| `EpochTime` | `{n : ℕ} → (L : ℝ) → (c : ℕ → Fin n → AddCircle L) → (∃ t, IsUniform L (c t)) → (ℕ → ℕ) → ℕ` | the same measure in **epochs**, for the asynchronous variant — the standard one; the epoch index is read through `EpochIndex` |
| `Colours` | `Plane.LightModel → ℕ → ℕ` | the survey's `colours`: the number of colours of the light of each robot, `0` for oblivious robots |

The **defaults** of the family — the value of every axis that the JSON does not fix
for the variant, taken at level `0` of the axis — are `defaults`, and the assumptions
of the standard variant are `standardAssumptions`;
`standardAssumptions_agrees` checks both against
`Claims.ring_deployment.assumptions_oriented`.  The **ignored axes** of the family
are `ignoredAxes`, which is empty (`ignoredAxes_nil`): the JSON records an empty
`ignore_axes` for `ring-deployment`, so every axis of the model is read by the model
of the variant.

### What is proved there

* `deploys_imp_approx` — **exact deployment implies ε-approximate deployment**
  (with `ε = 0`): a run that puts the robots at equal distance from one another also
  puts them within every tolerance of the distance between two neighbours;
* `gap_uniform_perm` — **the gap of a uniform deployment is exactly `d = L/n`**;
  with `clockwise_uniform`, the clockwise arc between two robots of a uniform
  deployment is the number of steps between them times `d`;
* `clockwise_of_mem`, `clockwise_of_neg_mem`, `clockwise_self`, `clockwise_eq` — the
  geometry of the ring: the representative of a point of the ring in `[0, L)`, the
  arc to a point *behind* the origin, the arc from a point to itself;
* `steps_pos_of_ne`, `steps_lt`, `steps_next`, `nextIdx_ne` — the number of steps
  clockwise between two robots;
* `deploymentTime_spec`, `deploymentTime_le`, `deploymentTime_eq_zero` — the time
  measure is the first success and the least one, and it is `0` when the robots are
  already deployed in round `0`;
* `colours_oblivious`, `colours_of_light` — the colour measure is `0` without a
  light, and the number of colours of the light with one;
* **non-vacuity, for both readings of the goal**: `goal_trivial` and
  `goalApprox_trivial` (each goal is met by the trivial instance — the uniform
  configuration, in which nobody moves), and `goal_not_trivial` and
  `goalApprox_not_trivial` (no goal is met by every run: the robots cannot all stand
  at the same point of the ring).

All the declarations depend only on `propext`, `Classical.choice` and `Quot.sound`
(`#print axioms`, checked).

The **inclusions between the values of the axes** are the ones of the shared layers,
and the goal layer does not repeat them: `Plane.RigidMove.nonRigid` (movement),
`Plane.seesLimited_of_unlimited` (visibility), `Plane.PlaneNoFaults.crash` (faults),
`Plane.Frames.monotone` (frames), `Common.Multiplicity.strongDeterminesWeak`,
`Common.Multiplicity.weakDeterminesNone` and
`Common.Multiplicity.strongDeterminesNone` (multiplicity),
`Common.LightAccess.toPlane_ofPlane` and `Common.LUMI_subsumes` (memory),
`Schedule.IsFSync.isSSync` and `Schedule.IsSequential.isSSync` (scheduler).

### What the goal layer does **not** give

* the **bridge from an asynchronous schedule to a run** (the epochs): the engine of
  `Common/Round.lean` leaves it to the domain layers, and the standard variant is
  asynchronous: **PENDING**, `MobilityMatters/Plane/LCM.lean`;
* the **knowledge of `d`**: [Flocchini2008Deployment], Theorem 2, assumes that the
  sensors "know `d`" (or that `d` is computable for them).  This is a
  *precondition* of the result, not an axis of the family, and it is not part of the
  goal; the model layer has to say how the algorithm is given `d`.

The **ring as a Look–Compute–Move system** is not in the goal layer, but it is in
the library: the assembler builds it
(`MobilityMatters.Assemble.GraphRobots.circleSystem`: the positions are points of
`AddCircle L`, the view of a robot is the set of the robots and their positions --
the *unlimited* visibility of the variant -- and the move is a displacement along
the ring), and the model of the family is read on it (`circleTask`, `circleGoal`).

---

## 2. The obligations, one row each

`STATED ONLY` means: the obligation is stated over the model of the variant --
`MobilityMatters/Survey/RingDeployment/Models.lean` writes `model_oriented` and
proves that its assumptions are the ones the survey records
(`model_oriented_assumptions`) -- but the obligation is not settled yet.

| # | variant | obligation (`Claims.ring_deployment.…`) | what the survey records | goal in Lean | status | where |
|---|---|---|---|---|---|---|
| 1 | `oriented` | `obligation_Flocchini2008Deployment_oriented_0` | result (introductory and best) [Flocchini2008Deployment]: exact self-deployment is possible on an **oriented** ring when the sensors know `d`; agents `-`, **0 colours**, memory `-`, time `finite` (precondition: "`d` known for exact deployment") | `Goal` | PROVED — accepted 18 Nov 2026 on the user's instruction (hub task 119, proof submitted 16 Nov 2026; axiom audit standard only; serial root build passed) (`ExactProtocolRows.obligation_Flocchini2008Deployment_oriented_0`). Earlier: **STATED ONLY** — 6 Nov 2026: faithful over the team-from-instance model (`ClaimT` on every team, own-frame Locate, `d` known, distinct starts); not proved, the protocol is missing. Earlier, over the legacy model: (the model cannot host the claim: the *Look* of the circle does not tell a robot its own position, so the deployment of **two robots or more** is impossible in the model — `no_deployment_of_two_or_more`; the only team that meets the goal of the model is the degenerate team of **one** robot, `oneRobot_meets_the_goal`, which is the same kind of vacuity as the "already deployed, never moves" program of the previous version of the file, so it is **not** recorded as a discharge) | `Proofs.lean`: `no_deployment_of_two_or_more`, `oneRobot_meets_the_goal`; hub task 119: `ExactProtocolRows.obligation_Flocchini2008Deployment_oriented_0`, MobilityMatters/Survey/RingDeployment/ExactProtocolRows.lean; independent automated review ok (16 Nov 2026); accepted 18 Nov 2026. Limits declared in the module: the model's ASYNC has atomic Look/Move within a round (stale-snapshot executions of the paper are not covered); time is unmeasured; moves are rigid. |
| 2 | `oriented` | `obligation_lb_Flocchini2008Deployment_oriented_0` | lower bound on `time`: **impossible**; bottleneck *symmetry* (Theorem 1 of [Flocchini2008Deployment]: exact self-deployment is impossible without a common orientation, even semi-synchronously, with unlimited memory and unlimited visibility) | `Goal` | **NOT STATED** — withdrawn 18 Nov 2026 (hub task 120; reviewed table `LOWER_NOT_STATED` of `scripts/formalize.py`): the precondition is the unoriented ring, not a value of the variant; Theorem 1 is proved in the paper's own model, `UnorientedBridge.flocchini2008_theorem1` (even n, oblivious robots); persistent memory and odd n are not stated. Earlier: STATED ONLY — 6 Nov 2026: `QuestionT` on every team over the team-from-instance model; its precondition (the unoriented ring) is still not a value of the variant, and with the protocol of Theorem 2 the row would be false in the model, so the survey's lower bound is still not stated. Earlier: (re-checked 23 Oct 2026 against `Variants/RingDeployment/Oriented.lean`, `theorem1_not_solves`, which proves Theorem 1 in the paper's model -- unoriented, SSYNC, oblivious, even `n`, the robot's own position in its view; **no bridge**: `model_oriented` has chirality, an async scheduler and a blind Look, and no frames axis to remove, so the two models disagree and no refutation or `PROVED (VACUOUS)` is recorded; the precondition restricts the claim to the **unoriented** ring — a setting the family's single variant does not have; and in the model the claim of the survey does hold, through the degenerate team of one robot, so the model does not state the lower bound: `obligation_lb_Flocchini2008Deployment_oriented_0_not_stated`) | `Proofs.lean`: `obligation_lb_Flocchini2008Deployment_oriented_0_not_stated` |
| 3 | `oriented` | `obligation_optimal_colours_oriented` | optimality of `colours`: **tight**, `0` ("No colours") | `Colours OBLOT c = 0` | PROVED — accepted 18 Nov 2026 on the user's instruction (hub task 119, proof submitted 16 Nov 2026; axiom audit standard only; serial root build passed) (`ExactProtocolRows.obligation_optimal_colours_oriented`). Earlier: **STATED ONLY** — 6 Nov 2026: faithful over the team-from-instance model (`ColourComplexityIsT M 0 Bound.finite`); the lower half is trivial there too (`obligation_optimal_colours_oriented_lower_half_T`), the upper half is row 1 with `0` colours. Earlier: (the colour measure of the model is `0` for every algorithm, so the lower half of the tightness is trivial — `model_oriented_colours`, `obligation_optimal_colours_oriented_lower_half`; the upper half needs an algorithm that meets the goal in every instance, and the model has only the degenerate team of one robot) | `Proofs.lean`: `model_oriented_colours`, `obligation_optimal_colours_oriented_lower_half`; hub task 119: `ExactProtocolRows.obligation_optimal_colours_oriented`, MobilityMatters/Survey/RingDeployment/ExactProtocolRows.lean; independent automated review ok (16 Nov 2026); accepted 18 Nov 2026. The upper half is row 1; the lower half (`0 ≤ c`) is trivial in this model (colour measure `0` for oblivious robots) and is re-proved inline rather than imported from `obligation_optimal_colours_oriented_lower_half_T`. |

All three rows are **STATED ONLY**: the model of the variant cannot host any of them.
The content of the file is the **diagnosis**, and it is proved.

### The open question

| open question (Lean name) | the survey's question | status | where |
|---|---|---|---|
| `open_oriented_ring_deployment_0` | [Flocchini2008Deployment]: "Is knowledge of `d` necessary for exact deployment on an oriented ring? Which capabilities allow asynchronous exact deployment on unoriented rings?" | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: DISCHARGED (trivially) (the generated obligation is the placeholder `True` — the question names no measure a model can state — so it is discharged trivially; the question itself is not settled) | `Proofs.lean`: `open_oriented_ring_deployment_0` |

It is not an obligation: the generator records it as `True`, because the question
names no measure that a model can state; the survey's own words are in the docstring
of the obligation.

---

## 3. The diagnosis: the *Look* of the circle is blind

The **model** of the variant is the assembled model of
`MobilityMatters.Assemble.GraphRobots.assemble`, over the axes of the variant
`oriented` and the goal of the family.  Two things about it decide what the
obligations can mean, and both are now the case.

* **The start is the adversary's.**  The deployment of the survey is from an
  *arbitrary* configuration, so the start is part of the **instance**
  (`CircleInstance.start`: the point every robot of a team of `k` robots stands on at
  the beginning) and not of the program: the program of this family has no
  `initPos`.  The instances do not all share a start
  (`circle_instances_do_not_share_a_start`: two instances of the same team with
  different, well-formed placements), so a claim cannot be discharged by one
  particular placement.  This is the repair of the previous version of the file, in
  which the program chose the start and the "already deployed, never moves" program
  discharged the rows of the family.
* **The *Look* of the circle is blind.**  The view of the circle
  (`Assemble.GraphRobots.circleSystem`) is the whole configuration, indexed by the
  robots, and `circleSystem.look` **ignores the robot that looks**
  (`circleView_blind`): a robot does not know which of the points it sees is its own.
  The plane's own system (`Plane.planeSystem`, `Plane/LCM.lean`) does give the robot
  its own position -- the `own` field of its snapshot -- but the circle's system does
  not.

The second point is fatal for the family, and the file proves it:

* **Every robot computes the same action** (`circleAction_common`): the robots of a
  program have the same state, they see the same view, and the *Compute* of the model
  is a function of the state and of the view.  A protocol that uses the **own** gap
  of the robot -- the protocol *Uniform Known* of [Flocchini2008Deployment] (§4) and
  the median algorithm of `Theorems/RingDeploymentOdd` -- is therefore **not a
  program of this model**.
* **The team translates rigidly** (`step_all_active`, `allActive_diff`): in a round in
  which the whole team is activated, every robot moves by the same amount, so the
  **differences** between the positions never change and the **gaps** of the
  configuration are invariant.
* **The execution in which everybody acts at once is admitted** by the asynchronous
  semantics of the variant (`togetherExecution_sched`): the `async` value of the
  *scheduler* axis admits the executions whose round schedule is **fair** and that
  are the trace of a **fair asynchronous execution** (`Scheduler.holds`,
  `Common/Async.lean`).  This is the replacement of the *frozen* execution of the
  previous version of the file: the frozen execution is **not** admitted any more
  (`Scheduler.frozen_not_admitted`), but the execution in which everybody acts at once
  is.
* **The deployment of two robots or more is impossible** in the model
  (`no_deployment_of_two_or_more`, `model_oriented_no_deployment`): the adversary
  places the whole team at the same point (`togetherInstance`) and activates
  everybody in every round; the team then translates rigidly, the robots stay at the
  same point, and a configuration in which all the robots stand at the same point is
  not a uniform deployment (`not_uniform_of_together`).

**The only teams that meet the goal of the model are the degenerate ones** -- a team
of **one** robot, for which the uniform deployment is trivial and a program that
never moves meets the goal in every instance (`oneRobot_meets_the_goal`,
`claim_of_the_one_robot_team`).  That is the same kind of vacuity as the "already
deployed, never moves" program of the previous version of the file, and for the same
reason it is **not** recorded as a discharge.

### What the two algorithms of the family give, and what they do not

* **The oriented-ring algorithm of [Flocchini2008Deployment]** -- exact self
  deployment on an **oriented** ring when the sensors know `d` (§4, the protocol
  *Uniform Known*) -- is the *real content* of the variant `oriented`, and the model
  of the variant has the two preconditions it needs: the ring is **oriented** (the
  move of the circle is a displacement **clockwise**) and `d` is **known** (the
  program is told the length `L` and the number of robots, so it computes
  `d = L/k`; the knowledge of `d` is a precondition of the result, not an axis of
  the family).  It is nevertheless **not a program of the model**, because it uses the
  robot's own gap and the *Look* of the circle does not tell the robot its own
  position.  The library therefore says **nothing** about the result of
  [Flocchini2008Deployment]: the theorems of the file are facts about the *model*,
  not about the survey.
* **The median algorithm of `MobilityMatters.Theorems.RingDeploymentOdd`** -- the
  "if" direction of the report's Theorem 5 (`proof/ring-deployment-unknown-d.md`) --
  gives exact deployment on the **unoriented** ring of odd `n`; its main theorem
  `median_algorithm_deploys` is
  **unconditional** in the model of that file (SSYNC, non-rigid moves, global frame;
  the ASYNC case and frame independence are not formalised), and it is stated in the model of
  that file (a configuration lifted to the line, `RingDeploymentOdd.Conf`), not in
  the model of the variant.  The family has **one** variant, the **oriented** one, so
  that theorem does not apply to `model_oriented` either.  It is also not a program
  of the model of the variant, for the same reason: the median algorithm computes
  the target of a robot from **its own** index among the robots.

---

## 4. The assumptions of the variant, and where they are realised

| variant | assumptions (JSON) | Lean components |
|---|---|---|
| `oriented` | body = point; visibility = unlimited; opacity = transparent; faults = none; frames = chirality | goal `Goal`; body = point → `Plane.PointConfig`; visibility = unlimited → `Plane.SeesUnlimited`; opacity = transparent → `Plane.SeesTransparent`; faults = none → `Plane.PlaneNoFaults`; frames = chirality → `Plane.CommonChirality`; scheduler = async → `Schedule.IsAsync`; memory = oblivious → `Plane.OBLOT`; movement = non-rigid → `Plane.NonRigidMove` (δ); multiplicity = none → `Common.Multiplicity.none`; algorithm = deterministic → `Plane.DeterministicCompute`; ids = anonymous → `Plane.AnonymousRobots` |

The family **ignores no axis**: the `ignore_axes` of `ring-deployment.json` is the
empty list, so every axis of the model *mobile robots in the plane* is read by the
model of the variant.  The six axes the JSON does not fix take the level-`0` value of
the axis, and those are the `defaults` of the family; the empty list of ignored axes
is `ignoredAxes` (`ignoredAxes_nil`).

---

## 5. What the obligations of the variant still need

| variant | the missing component | it will come from |
|---|---|---|
| `oriented` | the **own position** in the *Look* of the circle: without it, the deployment of two robots or more is impossible in the model (`no_deployment_of_two_or_more`), so the model cannot host the result of [Flocchini2008Deployment] nor the tightness of its colour measure | the assembler's `circleSystem.look` has to give the robot its own position, as `Plane.planeSystem` does (the `own` field of the snapshot) |
| `oriented` | the **epoch index** of an asynchronous execution (the bridge from an asynchronous schedule to the rounds it induces): the model measures the time by `0`, and the measure of the survey (`EpochTime`) is not read by the model | `MobilityMatters/Plane/LCM.lean` (PENDING) |

The **ring as a Look–Compute–Move system** is no longer missing: the assembler builds
it (`MobilityMatters.Assemble.GraphRobots.circleSystem`: the positions are points of
`AddCircle L`, the view of a robot is the set of the robots and their positions --
the *unlimited* visibility of the variant -- and the move is a displacement along
the ring), and the model of the family is read on it (`circleTask`, `circleGoal`).

The obligations need, on top of the model:

* the **knowledge of `d`**: the protocol *Uniform Known* of [Flocchini2008Deployment],
  §4.1, is parameterised by `d`; the model says that the program is told `L` and
  the number of robots `k` (`CircleProgram.compute` takes them as arguments), so it
  knows `d = L/k` (the survey records the knowledge of `d` as a precondition of the
  result, not as an axis);
* for the lower bound: the **unoriented** ring, i.e. a setting with `frames = none`,
  in which the two mirror-image teams of [Flocchini2008Deployment], §3, cannot be
  broken — the family's single variant does not have it, so the model layer has to
  decide whether it is a second variant of the family or a hypothesis of the
  obligation.  As it stands, the obligation is not stated by the model, and its row
  stays `STATED ONLY`;
* the **arbitrary initial configuration**: the result of [Flocchini2008Deployment]
  is about the robots deploying themselves *from any configuration*.  The repaired
  model has it — the start is the adversary's (`CircleInstance.start`) — but the
  *Look* of the circle does not let a robot use its own position, so the model
  cannot host the deployment.

---

## 6. The theorems of the discharge

`MobilityMatters/Survey/RingDeployment/Proofs.lean` (no `sorry`, no `axiom`; the
theorems use only `propext`, `Classical.choice` and `Quot.sound`, checked with
`#print axioms`).

| theorem | what it says |
|---|---|
| `model_oriented_colours` | the colour measure of the model is `0` for every algorithm: the robots of the variant are oblivious |
| `model_oriented_time` | the model measures no time: the time of every algorithm in every instance is `0` |
| `circlePoint` | the position of an entity of the circle, as a point of the circle (the arithmetic on the positions is the arithmetic of the circle) |
| `circleView_blind` | **the *Look* of the circle does not depend on the robot that looks**: a robot does not know which of the points it sees is its own |
| `circleAction` | the action of a robot on the circle: the distance it travels **clockwise**, computed from its view |
| `circleAction_common` | **two robots with the same state compute the same action** (they see the same view) |
| `step_all_active` | in a round in which the whole team is activated, every robot moves by the same amount: the configuration is translated rigidly |
| `allActiveConf`, `allActiveExecution` | the execution in which the whole team is activated in every round |
| `allActive_states` | the states of the robots stay equal |
| `allActive_diff` | **the differences between the positions of the robots never change**: the gaps of the configuration are invariant |
| `coe_ne_zero_of_mem`, `gap_ne_zero` | a number strictly between `0` and `L` is not zero on the circle; the gap `L/n` of a uniform deployment is not zero |
| `not_uniform_of_together` | a configuration in which all the robots stand at the same point is not a uniform deployment |
| `goal_isUniform` | the goal of the family says that the configuration is a uniform deployment at some round |
| `togetherInstance` | the instance in which the adversary places the whole team at the origin |
| `togetherExecution`, `togetherExecution_conf0`, `togetherExecution_sched` | the execution in which the whole team acts in every round, from the placement of the instance; it is **admitted** by the asynchronous semantics of the variant |
| `togetherExecution_not_goal` | that execution does **not** meet the goal of the family |
| `no_deployment_of_two_or_more` | **no admissible algorithm with a team of two robots or more meets the goal of the model in every instance** |
| `model_oriented_no_deployment` | the same, in the form of the model |
| `oneRobotProgram`, `oneRobotAlgorithm`, `oneRobotAlgorithm_admissible` | the program of the **degenerate** team of one robot, which never moves |
| `step_of_noMove`, `noMove_conf_const` | a program that never moves changes nothing |
| `oneRobot_meets_the_goal'`, `oneRobot_meets_the_goal` | the degenerate team of one robot meets the goal of the model in every instance |
| `claim_of_the_one_robot_team` | the claim of the survey holds in the model, with any bound on the colours -- through the degenerate team |
| `obligation_lb_Flocchini2008Deployment_oriented_0_not_stated` | **row 2**: the lower bound of the survey does not hold in the model (the model is the **oriented** ring, where the claim of the survey holds, through the degenerate team), and this is not a result about the survey |
| `model_oriented_colours`, `obligation_optimal_colours_oriented_lower_half` | **row 3**: the colour measure of the model is `0` for every algorithm: the lower half of the tightness the survey records is trivial |
| `legacy_oriented` | (6 Nov 2026) the legacy fixed-team model `assemble axes_oriented goal_oriented`; every theorem above is about it |
| `model_oriented_coloursAt` | (6 Nov 2026) the generated model: the colours of every rule are `0` on every instance |
| `obligation_optimal_colours_oriented_lower_half_T` | (6 Nov 2026) the lower half of row 3 in the generated model (trivial) |
| `claimT_team_one` | (6 Nov 2026) the sub-family `exact 1` of row 1 in the generated model: the rule that never moves; degenerate, not a discharge |
| `open_oriented_ring_deployment_0` | the open question is a placeholder (`True`) in the generated file, and is discharged as such: the question itself is not settled |

---

## 7. References

* [Flocchini2008Deployment] Paola Flocchini, Giuseppe Prencipe, Nicola Santoro.
  *Self-deployment of mobile sensors on a ring.* Theoretical Computer Science
  402(1):67–80, 2008 (ALGOSENSORS 2006). §3 (the unoriented ring, Theorem 1: the
  impossibility of exact deployment), §4 (the oriented ring with `d` known,
  Theorem 2 and the protocol *Uniform Known*), §5 (the oriented ring with `d`
  unknown, Theorem 4 and the protocol *Uniform Unknown*, which gives ε-approximate
  deployment).
* `proof/ring-deployment-unknown-d.md`: the report of the survey's open question for
  this family (Theorem 5, the median algorithm, and the parity characterisation).

## Rows added 6 Nov 2026

| Obligation | Variant | Statement in words | Status |
|---|---|---|---|
| `open_oriented_ring_deployment_0` | `oriented` | Is knowledge of $d$ necessary for exact deployment on an oriented ring? Which capabilities allow asynchronous exact deployment on unoriented rings? [Flocchini2008Deployment] | NOT STATED (hub task 347, 25 Dec 2026): text only, a comment in the claims file; earlier: VACUOUS (placeholder True). |
