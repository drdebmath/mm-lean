# `partitioning-plane` — the goal layer, and the status of the family's obligations

**Family:** `partitioning-plane` — 1 variant (`k-epf`), 2 obligations
(`data/problems/partitioning-plane.json`; the obligations are the
`Claims.partitioning_plane.obligation_…` definitions of
`MobilityMatters/Formalization/Claims.lean`, namespace `partitioning_plane`).
**Goal layer:** `MobilityMatters/Survey/PartitioningPlane/Goal.lean`
(module `MobilityMatters.Survey.PartitioningPlane.Goal`).

**Status of this file:** the *goal* of the family and its *measures* are fixed in
Lean, once; the *model* of the variant, and therefore every obligation, is still
missing.

---

## 1. What the goal layer gives

The family has **one** goal, in two readings that coincide: the goal of the
family, and the goal of its single variant.

| Lean declaration | signature | the reading |
|---|---|---|
| `Goal` | `{n : ℕ} → Finset Plane.P → (ℕ → Plane.Config n) → Prop` | **partitioning**: the robots form `k` groups of exactly `n / k` robots, each group gathered at its own given **fixed point**, and stay there — this is `Specs.Partitions`, the specification tagged `-- problem: partitioning-plane` |
| `GoalKEpf` | `{n : ℕ} → Finset Plane.P → (ℕ → Plane.Config n) → Prop` | the **goal of the variant `k-epf`** — the *k*-EPF problem of [Bhagat2021kCircle] (§1), together with *k*-circle formation; `goalKEpf_iff` says it is the goal of the family |

with the supporting notions of a **group** and of a **partition**:

| Lean declaration | signature | what it is |
|---|---|---|
| `robotsAt` | `{n : ℕ} → Plane.Config n → Plane.P → ℕ` | the number of **robots** standing at a point — the size of the **group** that a fixed point receives |
| `ValidPartition` | `{n : ℕ} → Finset Plane.P → Plane.Config n → Prop` | a configuration is a **valid partition** of the fixed points: every robot stands at one of them, and each of them receives exactly `n / k` robots |
| `Instance` | `structure Instance (n : ℕ)` | an instance: the **start**, the `k` **fixed points**, `k > 0`, and the precondition `k ∣ n` (the papers' `k` is the *group size*, which the survey calls `n / k`) |
| `Instance.goal` | `{n : ℕ} → Instance n → (ℕ → Plane.Config n) → Prop` | the goal of an instance: the run starts there and the robots form the groups of the instance |

The goal is also read on the runs that the Look–Compute–Move engine of
`Common/Round.lean` produces: `positions` is the run of an execution (the positions
of the entities, round by round), and

| Lean declaration | signature | the reading |
|---|---|---|
| `ExecGoal` | `{n : ℕ} → {sys : Common.System (Fin n)} → … → Finset Plane.P → (sys.Pos = Plane.P) → Prop` | the goal of the family, read on an **execution** of a Look–Compute–Move system whose positions are points of the plane |

The **measures** of the family (`partitioning-plane.json`, `measures`):

| Lean declaration | signature | the measure |
|---|---|---|
| `PartitioningTime` | `{n : ℕ} → Finset Plane.P → (ℕ → Plane.Config n) → (∃ t, ValidPartition Q (c t)) → ℕ` | the survey's `time`: the first round at which the robots form a valid partition (rounds, for FSYNC and SSYNC) |
| `EpochTime` | `{n : ℕ} → Finset Plane.P → (ℕ → Plane.Config n) → (∃ t, ValidPartition Q (c t)) → (ℕ → ℕ) → ℕ` | the same measure in **epochs**, for the asynchronous variant — the standard one; the epoch index is read through `EpochIndex` |
| `Colours` | `{ι : Type*} → Common.System ι → [Fintype sys.Light] → Common.LightAccess → ℕ` | the survey's `colours`: the number of colours of the light of each robot, **no colour** for the oblivious robots of this family |

The **defaults** of the family — the value of every axis that the JSON does not
fix for the variant — are `defaults`, and the assumptions of the standard variant
are `standardAssumptions`; `standardAssumptions_agrees` checks the latter against
`Claims.partitioning_plane.assumptions_k_epf`.  The **ignored axes** of the family
are `ignoredAxes`, which is empty (`ignoredAxes_nil`): the JSON records an empty
`ignore_axes` for `partitioning-plane`, so every axis of the model is read by the
model of the variant.

### What is proved there

* `goal_iff_validPartition` — the goal is the two halves the survey's statement
  names: the robots **reach** a valid partition of the fixed points, and they
  **keep** it (`c t = c T` for every `t ≥ T`);
* `goal_imp_eventuallyForever` — the goal is the temporal goal of
  `Common/Goals.lean`: from the round in which the robots reach their groups on,
  the configuration is a valid partition in every round;
* `eventuallyForever_imp_goal` — the converse of that reading, at the level of the
  two halves;
* `goalKEpf_iff` — the goal of the variant `k-epf` is the goal of the family;
* `validPartition_covers` — a valid partition of `k` fixed points, when `k`
  divides `n`, is a genuine partition of the robots: the `k` groups hold `n / k`
  robots each, and together they hold all `n` robots; `group_size` — every group
  has that size; `group_size_pos` — the group size is positive, so every fixed
  point really receives a group and the goal is not vacuous;
* `goal_singleton_iff_gathersAt`, `goal_singleton_imp_gathers` — **partitioning
  with one fixed point is gathering at that point**: the *easy extreme* of the
  family, and the relation to the sibling family `gathering`;
* `partitioningTime_spec`, `partitioningTime_le`, `partitioningTime_eq_zero` —
  the time measure is the first success, the least one, and it is `0` when the
  robots are already partitioned in round `0`;
* `colours_oblivious`, `colours_of_light`, `colours_of_the_standard_variant` —
  the colour measure is `0` for the oblivious robots of the standard variant;
* `standardAssumptions_agrees`, `standardAssumptions_agrees_with_claims` — the
  standard values of the family are the ones the survey records for the standard
  variant, plus the defaults; `standardAssumptions_covers` — the family **ignores
  no axis**;
* **non-vacuity, for both readings of the goal**: `goal_trivial` and
  `goalKEpf_trivial` (each goal is met by the trivial instance — two robots, two
  fixed points a unit apart, one robot at each), `not_goal_togetherRun` and
  `not_goalKEpf_togetherRun` (two robots at the same point are never two groups
  of one robot), and `not_goal_swappingRun` (two robots that exchange their fixed
  points in every round reach a valid partition in every round and never *keep*
  it: the goal is not merely "reach a partition").

All the declarations depend only on `propext`, `Classical.choice` and
`Quot.sound` (`#print axioms`, checked).

The **inclusions between the values of the axes** are the ones of the shared
layers, and the goal layer does not repeat them: `Plane.RigidMove.nonRigid`
(movement), `Plane.seesLimited_of_unlimited` (visibility),
`Plane.PlaneNoFaults.crash` (faults), `Plane.Frames.monotone` (frames),
`Common.Multiplicity.strongDeterminesWeak`, `Common.Multiplicity.weakDeterminesNone`
and `Common.Multiplicity.strongDeterminesNone` (multiplicity),
`Common.LightAccess.toPlane_ofPlane` and `Plane.LUMI_subsumes` (memory),
`Schedule.IsFSync.isSSync` and `Schedule.IsSequential.isSSync` (scheduler).

### What the goal layer does **not** give

* the **model of the variant** `k-epf`: a `Formalization.Model` whose
  `assumptions` are `Claims.partitioning_plane.assumptions_k_epf`, whose `goal`
  and `Solves` are `Goal` (read on an execution through `ExecGoal`), and whose
  `time` and `colours` are `PartitioningTime` (resp. `EpochTime`) and `Colours`:
  done (#724), `MobilityMatters/Survey/PartitioningPlane/Models/KEpf.lean`;
* the **assembler of the plane** — `assemble : <axis values> →
  Formalization.Model` in `MobilityMatters/Assemble/Plane.lean`: **PENDING** (the
  only assembler that exists is `MobilityMatters/Assemble/Search.lean`);
* the **epoch index** of an asynchronous execution: the engine of
  `Common/Round.lean` leaves "the relation between an asynchronous schedule and
  the rounds it induces" to the domain layers, and the standard variant is
  asynchronous: **PENDING**, `MobilityMatters/Plane/LCM.lean`.

---

## 2. The obligations, one row each

`PENDING model` means: the obligation cannot even be stated over a model of the
family, because the model of the variant does not exist yet.

| # | variant | obligation (`Claims.partitioning_plane.…`) | kind | what the survey records | goal in Lean | status |
|---|---|---|---|---|---|---|
| 1 | `k-epf` | `obligation_Bhagat2021kCircle_k_epf_0` | `Claim` | result (introductory and best) [Bhagat2021kCircle]: with one common axis, the configurations and the numbers `k` of fixed points for which exactly `n/k` robots can gather at each of the given fixed points are **characterised**; agents `-`, **0 colours**, memory `-`, time `finite` ("Introductory and current best. Also `k`-circle formation: disjoint circles of `n/k` robots each, centred at the fixed points.") | `Goal` | PROVED (`Solver.obligation_Bhagat2021kCircle_k_epf_0_at_model_proved`) — hub task 7084, accepted 25 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (restated 24 Dec 2026, audits #302 and #6097: on the starts outside the unsolvability criterion of [Bhagat2021kCircle] Theorem 1, `¬ IsI5Odd`, the class of Theorem 4 p. 23; the class is inhabited, `RowsKEpf.obligation_Bhagat2021kCircle_k_epf_0_at_model_inhabited`). The former reading over every start is false (`RowsKEpf.every_start_result_false`), which does not contradict the source. Caveat (25 Dec 2026, #7060): the row asks for one program for each group size `n / |F|`, because the algorithm of Theorem 4 reads the group size `k`. One program for all group sizes does not exist in the model (`RowsKEpf.Part2.uniform_result_false`): it sees no multiplicities and is not told the group size. Theorem 4 itself is NOT FORMALISED. No k-epf lower-bound row: the mirror-twin argument transfers but the paper does not state it. proof submitted 25 Dec 2026 (hub task 7084: `RowsKEpf.Solver.obligation_Bhagat2021kCircle_k_epf_0_at_model_proved`, MobilityMatters/Survey/PartitioningPlane/Rows/KEpf/Solver.lean; independent automated review ok; coordinator acceptance pending) |
| 2 | `k-epf` | `obligation_optimal_colours_k_epf` | `ColourComplexityIs` | optimality of `colours`: **tight**, `0` ("No colours") | `Colours` | PROVED (`Solver.obligation_optimal_colours_k_epf_at_model_proved`) — hub task 7084, accepted 25 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (restated 24 Dec 2026, audits #302 and #6097: on the starts outside the unsolvability criterion of [Bhagat2021kCircle] Theorem 1, `¬ IsI5Odd`, the class of Theorem 4 p. 23; the class is inhabited, `RowsKEpf.obligation_optimal_colours_k_epf_at_model_inhabited`). The former reading over every start is false (`RowsKEpf.every_start_colours_false`), which does not contradict the source. Caveat (25 Dec 2026, #7060): the row asks for one program for each group size `n / |F|`, because the algorithm of Theorem 4 reads the group size `k`. One program for all group sizes does not exist in the model (`RowsKEpf.Part2.uniform_colours_false`): it sees no multiplicities and is not told the group size. Theorem 4 itself is NOT FORMALISED. proof submitted 25 Dec 2026 (hub task 7084: `RowsKEpf.Solver.obligation_optimal_colours_k_epf_at_model_proved`, MobilityMatters/Survey/PartitioningPlane/Rows/KEpf/Solver.lean; independent automated review ok; coordinator acceptance pending) |

### The claims the generator records as text only

One of the survey's claims for this family is recorded in `Claims.lean` as
**text**, because the model cannot state it:

* the **optimality of `time`** for `k-epf`: the survey records it as *unknown*
  (its note is "—"), so there is nothing to state. Audit #302: FAITHFUL (unknown; the O(m²k) epochs of p.22 are k-circle under rigid moves).

### The open question

These are not obligations: the survey asks for a *different* task, and the
generator could not make the question into a claim over a model (the question
names no measure the model can state), so the Lean record is `True` with the
survey's words in the docstring.

| open question (Lean name) | the survey's question | status |
|---|---|---|
| `open_k_epf_partitioning_plane_0` | [Bhagat2021kCircle]: "Partitioning into `k` groups of size `n/k` at points chosen by the robots (no fixed points given)." | NOT STATED (audit #302: a different problem, with no fixed points given; the generated `True` is a placeholder, not counted). |

---

## 3. The assumptions of the variant, and where they are realised

| variant | assumptions (JSON) | Lean components |
|---|---|---|
| `k-epf` (the **standard** variant) | body = point; visibility = unlimited; opacity = transparent; faults = none; frames = one-axis | goal `GoalKEpf`; body = point → `Plane.PointConfig`; visibility = unlimited → `Plane.SeesUnlimited`; opacity = transparent → `Plane.SeesTransparent`; faults = none → `Plane.PlaneNoFaults`; frames = one-axis → `Plane.OneAxis`; scheduler = async → `Schedule.IsAsync`; memory = oblivious → `Plane.OBLOT`; movement = non-rigid → `Plane.NonRigidMove` (δ); multiplicity = none → `Common.Multiplicity.none`; algorithm = deterministic → `Plane.DeterministicCompute`; ids = anonymous → `Plane.AnonymousRobots` |

The family **ignores no axis**: the `ignore_axes` of `partitioning-plane.json` is
the empty list, so every axis of the model *mobile robots in the plane* is read by
the model of the variant.  The six axes the JSON does not fix take the level-`0`
value of the axis, and those are the `defaults` of the family; the empty list of
ignored axes is `ignoredAxes` (`ignoredAxes_nil`).

Note on the **multiplicity** axis: the JSON does not record it, so it takes its
level-`0` value (`none`).  The level-`0` value is the *hostile* one, and the
paper's own model may fix it more strongly (as it does for `k-grouping`, whose
paper says that "a robot can tell the number of robots residing in the same
point").  If it does, that is a **precondition** of the result, to be recorded
by the model layer, and not a change of the goal.

---

## 4. What the model of the variant still needs

| variant | the missing component | it will come from |
|---|---|---|
| `k-epf` | the **model** of the variant: a `Formalization.Model` whose `assumptions` are `Claims.partitioning_plane.assumptions_k_epf`, whose `goal` and `Solves` are `Goal` (resp. `GoalKEpf`), and whose `time` and `colours` are `PartitioningTime` (resp. `EpochTime`) and `Colours` | model: done (#724), `Survey/PartitioningPlane/Models/KEpf.lean`, over the plane engine with landmarks (`composeLandmarkT`) |
| `k-epf` | the **assembler of the plane** (`assemble : <axis values> → Formalization.Model`) and the **epoch index** of an asynchronous execution | plane assembler with landmarks: done (#724); epoch index: PENDING (`EpochTime` takes an unconstrained `ep`; no row reads it) |

The obligations need, on top of the model:

* the **characterisation** of [Bhagat2021kCircle] is a statement about *which
  starts* are solvable.  The start is part of the **instance**
  (`Instance.start`), and the divisibility `k ∣ n` is a precondition of the
  result (`Instance.divides`); the model layer has to say which instances the
  claim quantifies over;
* the **parity obstruction** of the family: with `n = 6`, `k = 2` and the two
  fixed points on a line of symmetry `L` of the start, three **mirror twins** on
  each side of `L` stay mirror images for ever, so every point of `L` always
  holds an **even** number of robots and can never hold exactly `3`.  The same
  argument rules out every **odd group size** `n / k` whenever all the fixed
  points lie on a line of symmetry of the start that holds no robot.  This is a
  statement about the *model* — the adversary's choice of the local coordinate
  systems — and it is not proved in the goal layer;
* whether the robots **know `n`** (the number of robots) is not recorded by the
  survey.  The papers' `k` is the *group size*, and a robot has to recognise a
  *complete* group before it stops at its fixed point, so the model layer has to
  say how the algorithm is told what it needs; this is a precondition of the
  result, and not a change of the goal.

---

## 5. Notes for the main session

* **Count.** `Claims.partitioning_plane` contains **2** obligations (1 result and
  1 optimality claim) and 1 open question; the optimality of `time` is recorded as
  text only (see above).  The row of `verify/survey/STATUS.md` for this family
  says "1 variants, 2 obligations", and the table above agrees with it and with
  the generated file (`Claims.lean`), which is the one the obligations are taken
  from.
* **The module is not imported by `MobilityMatters.lean`** (that file is not
  this worker's to edit), so the progress page will show the goal file as
  *written* but not yet *in the library*.  It does compile on its own:
  `lake build MobilityMatters.Survey.PartitioningPlane.Goal`.
* **The goal layer does not depend on `MobilityMatters/Plane/LCM.lean`** (the
  plane's Look–Compute–Move system), so that it stays the goal layer alone; the
  model layer instantiates `ExecGoal` with the plane's own system.
* **The next step for this family** is a proof of [Bhagat2021kCircle] Theorem 4 (p. 23) over `model_k_epf`:
  the two rows on the starts outside `IsI5Odd` (`Survey/PartitioningPlane/StartClass.lean`),
  one program for each group size.

---

## 6. References

* [Bhagat2021kCircle] Subhash Bhagat, Bibhuti Das, Abhinav Chakraborty and
  Krishnendu Mukhopadhyaya. *k-Circle Formation and k-epf by Asynchronous
  Robots.* Algorithms 14(2):62, 2021. doi:10.3390/a14020062.
* [Efrima2009Partition] Asaf Efrima and David Peleg. *Distributed algorithms for
  partitioning a swarm of autonomous mobile robots.* Theoretical Computer Science
  410(14):1355–1368 (SIROCCO 2007), 2009. doi:10.1016/j.tcs.2008.04.042.  The
  survey records it as *Partitioning*: "in which `n` robots, at initially
  distinct positions, must divide themselves into `k` size-balanced subsets".

## Rows added 6 Nov 2026

| Obligation | Variant | Statement in words | Status |
|---|---|---|---|
| `obligation_Bhagat2021kCircle_k_epf_0` | `k-epf` | The survey records partitioning plane [Bhagat2021kCircle] with 0 colours, finite time. | PROVED (`Solver.obligation_Bhagat2021kCircle_k_epf_0_at_model_proved`) — hub task 7084, accepted 25 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (restated 24 Dec 2026, audits #302 and #6097: on the starts outside the unsolvability criterion of [Bhagat2021kCircle] Theorem 1, `¬ IsI5Odd`, the class of Theorem 4 p. 23; the class is inhabited, `RowsKEpf.obligation_Bhagat2021kCircle_k_epf_0_at_model_inhabited`). The former reading over every start is false (`RowsKEpf.every_start_result_false`), which does not contradict the source. Caveat (25 Dec 2026, #7060): the row asks for one program for each group size `n / |F|`, because the algorithm of Theorem 4 reads the group size `k`. One program for all group sizes does not exist in the model (`RowsKEpf.Part2.uniform_result_false`): it sees no multiplicities and is not told the group size. Theorem 4 itself is NOT FORMALISED. No k-epf lower-bound row: the mirror-twin argument transfers but the paper does not state it. proof submitted 25 Dec 2026 (hub task 7084: `RowsKEpf.Solver.obligation_Bhagat2021kCircle_k_epf_0_at_model_proved`, MobilityMatters/Survey/PartitioningPlane/Rows/KEpf/Solver.lean; independent automated review ok; coordinator acceptance pending) |
| `obligation_optimal_colours_k_epf` | `k-epf` | the measure `colours` of the variant "Exactly $n/k$ robots at each fixed point" is tight. No colours. | PROVED (`Solver.obligation_optimal_colours_k_epf_at_model_proved`) — hub task 7084, accepted 25 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY (restated 24 Dec 2026, audits #302 and #6097: on the starts outside the unsolvability criterion of [Bhagat2021kCircle] Theorem 1, `¬ IsI5Odd`, the class of Theorem 4 p. 23; the class is inhabited, `RowsKEpf.obligation_optimal_colours_k_epf_at_model_inhabited`). The former reading over every start is false (`RowsKEpf.every_start_colours_false`), which does not contradict the source. Caveat (25 Dec 2026, #7060): the row asks for one program for each group size `n / |F|`, because the algorithm of Theorem 4 reads the group size `k`. One program for all group sizes does not exist in the model (`RowsKEpf.Part2.uniform_colours_false`): it sees no multiplicities and is not told the group size. Theorem 4 itself is NOT FORMALISED. proof submitted 25 Dec 2026 (hub task 7084: `RowsKEpf.Solver.obligation_optimal_colours_k_epf_at_model_proved`, MobilityMatters/Survey/PartitioningPlane/Rows/KEpf/Solver.lean; independent automated review ok; coordinator acceptance pending) |
| `open_k_epf_partitioning_plane_0` | `k-epf` | Partitioning into $k$ groups of size $n/k$ at points chosen by the robots (no fixed points given). | NOT STATED (audit #302: a different problem, with no fixed points given; the generated `True` is a placeholder, not counted). |

## Audit #302 (22–25 Nov 2026)

Hub task 302 (audit of `k-epf`; independent review of 25 Nov 2026, ACCEPT WITH FOLLOW-UPS,
`lean-hub/builds/coordinator-review/indep-302.md`). Finding E-PP1: there is no generated model of `k-epf`
(`generate_models.py` has no `partitioning-plane` entry) and the plane engine has no landmarks (fixed points given
to the program); both are engine task #724, which also carries the start class of [Bhagat2021kCircle] Thm 4 p.23
(distinct start, `Instance.distinct`; ¬(C(0) ∈ I5 ∧ n/|F| odd), Thm 1 p.6) as its coordinator 2b, and the MODEL_NOTES
sentence that the paper counts epochs (§2 p.4) while the model counts rounds of the schedule. Multiplicity detection
`none` is faithful (the paper assumes none; Algokepf creates multiplicities only on the fixed points, p.24). Rows 1
and 2 are STATED ONLY over an unassembled model; the optimality of time is FAITHFUL (unknown); the open question is
NOT STATED (a different problem; the generated `True` is not counted). `EpochTime` takes an unconstrained epoch
index; no row reads it. Goal.lean docstring: the stale PENDING paths and the multiplicity hedge are replaced (25 Nov 2026).
Update of 24 Dec 2026: the model exists (#724), the start class is in the rows (`IsI5Odd`), and the rows are STATED ONLY on it.
