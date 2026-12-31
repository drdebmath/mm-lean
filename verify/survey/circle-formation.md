# `circle-formation` — the goal layer, and the status of the family's obligations

**Family:** `circle-formation` — 2 variants (`basic`, `ssync`), 5 obligations
(`data/problems/circle-formation.json`; the obligations are the
`Claims.circle_formation.obligation_…` definitions of
`MobilityMatters/Formalization/Claims.lean`, namespace `circle_formation`).
The survey records, for each of the two variants, the **optimality** of the
measure `time` as *unknown* ("Time not analysed"); the generator records those
as *text only*, and they are listed after the table.
**Goal layer:** `MobilityMatters/Survey/CircleFormation/Goal.lean`
(module `MobilityMatters.Survey.CircleFormation.Goal`).

**Status of this file:** the *goal* of the family and its *measures* are fixed in
Lean, once, with one definition per goal variant; the *models* of the two variants are
hand-written (`BasicModel.lean`, `SsyncModel.lean`, hub task 6903) and bound to the rows since 26 Dec 2026.

---

## 1. What the goal layer gives

The family has **one** goal, read once per variant: the robots reach **distinct
points of one common circle** and keep them.  The readings are in
`MobilityMatters/Survey/CircleFormation/Goal.lean`:

| Lean declaration | signature | the reading |
|---|---|---|
| `Goal` | `{n : ℕ} → (ℕ → Plane.Config n) → Prop` | the robots reach distinct points of one circle and keep them; this is `Specs.FormsCircle`, the specification tagged `-- problem: circle-formation` |
| `GoalBasic` | `{n : ℕ} → (ℕ → Plane.Config n) → Prop` | the goal of the variant `basic` (the **standard** one) — one definition per goal variant |
| `GoalSsync` | `{n : ℕ} → (ℕ → Plane.Config n) → Prop` | the goal of the variant `ssync` |

with the supporting definitions of the configuration-level half of the goal:

| Lean declaration | signature | what it is |
|---|---|---|
| `IsCircle` | `{n : ℕ} → Plane.Config n → Plane.P → ℝ → Prop` | the configuration is `n` **distinct** points of the circle of centre `o` and radius `r > 0` |
| `OnCircle` | `{n : ℕ} → Plane.Config n → Prop` | the configuration stands on *some* circle |
| `FinishedAt` | `{n : ℕ} → (ℕ → Plane.Config n) → ℕ → Prop` | the task is finished in round `t`: the configuration is on a circle and the robots keep it |
| `Instance` | `(n : ℕ) → Type` | an instance of the family: the **start** of the robots, which are **distinct** — the survey's own precondition |
| `Instance.goal` | `Instance n → (ℕ → Plane.Config n) → Prop` | the goal of one instance: the run starts at the instance's start and meets the goal |
| `GoalFrom` | `(Plane.Config n → ℕ → Plane.Config n) → Prop` | the goal of the family: from every start at **distinct** points, a circle is formed and kept |
| `StartsAt` | `(Plane.Config n → ℕ → Plane.Config n) → Prop` | the family of runs starts where it is said to (a condition on the *model*) |

and the geometry of a circle:

| Lean declaration | signature | what it is |
|---|---|---|
| `firstCoord_eq` | `{x₁ y₁ x₂ y₂ : ℝ} → (!₂[x₁, y₁] : Plane.P) = !₂[x₂, y₂] → x₁ = x₂` | two equal points of the plane have the same first coordinate |
| `vec_norm_sq` | `{a b : ℝ} → ‖(!₂[a, b] : Plane.P)‖ ^ 2 = a ^ 2 + b ^ 2` | the square of the norm of a point of the plane, in its two coordinates |
| `circlePoint` | `ℝ → Plane.P` | the point of the **unit circle** with the parameter `t` (the stereographic projection) |
| `dist_circlePoint` | `ℝ → dist (circlePoint t) 0 = 1` | the point of the unit circle is on the unit circle |
| `circlePoint_injective` | `{t s : ℝ} → 0 ≤ t → 0 ≤ s → circlePoint t = circlePoint s → t = s` | two non-negative parameters give two different points of the circle |
| `dist_ngonVertex` | `(o : Plane.P) → {r θ : ℝ} → 0 < r → (i : Fin n) → dist (ngonVertex o r θ i) o = r` | the **vertices of a regular `n`-gon lie on a circle**: the stronger task of the sibling family `uniform-circle-formation` reaches a circle as well |

The goal is also read on the runs that the Look–Compute–Move engine of
`Common/Round.lean` produces, and

| Lean declaration | signature | the reading |
|---|---|---|
| `ExecGoal` | `{n : ℕ} → {sys : Common.System (Fin n)} → {S} → {alg : Common.Algorithm sys S} → Execution sys alg → (sys.Pos = Plane.P) → Prop` | the goal of the family, read on an **execution** of a Look–Compute–Move system whose positions are points of the plane |

The **measures** of the family (`circle-formation.json`, `measures`):

| Lean declaration | signature | the measure |
|---|---|---|
| `CircleTime` | `{n : ℕ} → (c : ℕ → Plane.Config n) → Goal c → ℕ` | the survey's `time`: the first round in which the task is done — the robots stand at distinct points of one circle **and keep them** (rounds, for FSYNC and SSYNC) |
| `EpochTime` | `{n : ℕ} → (c : ℕ → Plane.Config n) → Goal c → (ℕ → ℕ) → ℕ` | the same measure in **epochs**, for the variant whose scheduler is ASYNC — the standard one; the epoch index is read through `EpochIndex` (the one of the sibling family `pattern-formation`) |
| `Colours` | `Plane.LightModel → ℕ → ℕ` | the survey's `colours`: the number of colours of the light of each robot, `0` for oblivious robots (it is the measure of the sibling family `pattern-formation`, reused and not restated) |

### What is proved there

* `goal_iff_formsCircle` — the goal of the family **is** the specification
  `Specs.FormsCircle`;
* `formsCircle_iff`, `goal_iff_finishedAt` — the goal says that there is a round in
  which the configuration is `n` distinct points of one circle and that the
  robots keep it;
* `goalBasic_iff`, `goalSsync_iff` — the goal of every **variant** is the goal of
  the family;
* `goal_imp_eventuallyForever` — the goal of the family is the temporal goal of
  `Common.Goals` "from some round on the configuration is a set of distinct points
  on one circle";
* `goal_imp_eventuallyConstant` — the goal says that the configuration does not
  change from the round the task is finished on: the robots *stay* on the circle;
* `goalFrom_imp_instanceGoal` — the goal of the family gives the goal of every
  instance;
* `dist_ngonVertex` — the vertices of a regular `n`-gon lie on a circle, so the
  *uniform* circle formation of the sibling family reaches a circle as well;
* `circleTime_spec`, `circleTime_le`, `circleTime_eq_zero`, `epochTime_le` — the
  time measure is the first success and the least one, and the epoch time is the
  epoch in which the task is done;
* `colours_oblivious`, `colours_of_light` — the colour measure is `0` without a
  light, and the number of colours of the light with one;
* **non-vacuity, for every goal**: `goal_satisfiable`, `goalBasic_satisfiable`,
  `goalSsync_satisfiable` (each goal is met by the trivial instance — the `n`
  robots that already stand at distinct points of the unit circle and never
  move), and `goal_satisfiable_of_isCircle` (any configuration that already is on
  a circle is such an instance);
* **non-triviality, for every goal**: `goal_not_trivial`, `goalBasic_not_trivial`,
  `goalSsync_not_trivial` (the robots that walk for ever never settle on a
  circle) and `goal_not_allAt`, `goalBasic_not_allAt`, `goalSsync_not_allAt` (the
  robots that all stand at one and the same point never form a circle, which is
  the survey's own remark that two robots on one point can never be separated);
* the **defaults** of the family agree with the assumptions the generated file
  records for the two variants (`basicAssumptions_agrees_with_claims`,
  `ssyncAssumptions_agrees_with_claims`, `defaultAssumptions_agrees`), every
  axis of the model has a value in them
  (`basicAssumptions_has_every_axis`, `ssyncAssumptions_has_every_axis`), and
  the family **ignores no axis** (`ignoredAxes_empty`).

All the declarations depend only on `propext`, `Classical.choice` and `Quot.sound`
(`#print axioms`, checked).

### What the goal layer does **not** give

* the **Look–Compute–Move system of the plane** — the `System` of
  `Common/Round.lean` whose positions are points of the plane — is written by the
  plane layer (`Plane/LCM.lean`, `Plane.planeSystem`).  The goal layer does **not**
  depend on it, so that it stays the goal layer alone: it reads the run of the
  generic engine (`PatternFormation.Execution.positions`, `ExecGoal`) and the
  components of the plane (`Plane/Robots.lean`), and the model layer instantiates
  `ExecGoal` with the plane's own system;
* the **epoch index** of an ASYNC execution is **PENDING** (the domain layer: the
  engine of `Common/Round.lean` says that the relation between an asynchronous
  schedule and the rounds it induces is left to the domain layer);
* the **smallest enclosing circle** (SEC) of a configuration, which the algorithm
  of [Flocchini2017Uniform] computes and never changes, and the **exclusive
  zones** of [Defago2008NonUniform], are **PENDING** (the model layer: they are
  conditions on the *configuration*, used by the algorithms, not by the goal);
* the **assembler** of the plane model (`MobilityMatters/Assemble/Plane.lean`,
  the `assemble` of `DESIGN.md`, §"Layer 2") is being written, and the goal of
  the family `circle-formation` is not yet one of the goals it packages
  (`PlaneFamily`): **PENDING**.

---

## 2. The obligations, one row each

| # | variant | obligation (`Claims.circle_formation.…`) | what the survey records | goal in Lean | status |
|---|---|---|---|---|---|
| 1 | `basic` | `obligation_Flocchini2017Uniform_basic_0` | result (best) [Flocchini2017Uniform]: a **uniform** circle is formed in ASYNC without chirality and with non-rigid moves, hence a circle is formed; agents `-`, **0 colours**, memory `-`, time `finite` (Theorem 6.1) | `Goal` | PROVED, **own program; implied by [Flocchini2017Uniform] Thm 6.1, not a formalisation of it (circle, not uniform circle; n = 1 outside the model)** (hub task 6903: `obligation_Flocchini2017Uniform_basic_0_proved`, MobilityMatters/Survey/CircleFormation/BasicSolver.lean; independent automated review ok; accepted 24 Dec 2026, Lean 95d53c1df) |
| 2 | `basic` | `obligation_optimal_colours_basic` | optimality of `colours`: **tight**, `0` ("No colours") | `Colours OBLOT c = 0` | PROVED, **own program; implied by [Flocchini2017Uniform] Thm 6.1, not a formalisation of it (circle, not uniform circle; n = 1 outside the model)** (hub task 6903: `obligation_optimal_colours_basic_proved`, MobilityMatters/Survey/CircleFormation/BasicSolver.lean; independent automated review ok; accepted 24 Dec 2026, Lean 95d53c1df) |
| 3 | `ssync` | `obligation_Defago2002Circle_ssync_0` | result (introductory) [Defago2002Circle]: a circle is formed in SSYNC, no chirality needed; **0 colours**, time `finite`; the survey records that the proofs are "only sketched" (as [Defago2008NonUniform] states) | `Goal` | PROVED, **statement of our own by our own ASYNC program; stronger than the cited source, not a formalisation of its algorithm, step cap, chirality or convergence** (hub task 6903: `obligation_Defago2002Circle_ssync_0_proved`, MobilityMatters/Survey/CircleFormation/SsyncSolver.lean; independent automated review ok; accepted 24 Dec 2026, Lean 95d53c1df) |
| 4 | `ssync` | `obligation_Defago2008NonUniform_ssync_1` | result (best) [Defago2008NonUniform]: a circle is formed in SSYNC and the robots then converge towards a uniform one, without reaching it; **0 colours**, time `finite`.  The survey records two **assumptions the JSON does not**: a common **chirality**, and "a maximum step length per robot instead of adversarial non-rigid moves" | `Goal` | PROVED, **statement of our own by our own ASYNC program; stronger than the cited source, not a formalisation of its algorithm, step cap, chirality or convergence** (hub task 6903: `obligation_Defago2008NonUniform_ssync_1_proved`, MobilityMatters/Survey/CircleFormation/SsyncSolver.lean; accepted 24 Dec 2026, Lean 95d53c1df; at the hand-written `model_ssync`, whose robots have neither chirality nor a step cap) |
| 5 | `ssync` | `obligation_optimal_colours_ssync` | optimality of `colours`: **tight**, `0` ("No colours") | `Colours OBLOT c = 0` | PROVED, **statement of our own by our own ASYNC program; stronger than the cited source, not a formalisation of its algorithm, step cap, chirality or convergence** (hub task 6903: `obligation_optimal_colours_ssync_proved`, MobilityMatters/Survey/CircleFormation/SsyncSolver.lean; independent automated review ok; accepted 24 Dec 2026, Lean 95d53c1df) |

### The two records the generator states as text only

For **each** of the two variants the survey records the optimality of the measure
`time` as **unknown** ("Time not analysed").  The generator writes no proposition
for them, and keeps the survey's own words in a comment of the generated file.
They will become propositions when the model of the variant exists and the time
measure of the model is the one of this file (`CircleTime` for the `ssync`
variant, `EpochTime` for the standard `basic` variant).

### The open questions

The family has **none**: `data/problems/circle-formation.json` records `"open": []`
for both variants.

---

## 3. The assumptions of each variant, and where they are realised

The full table is in the docstring of
`MobilityMatters/Survey/CircleFormation/Goal.lean`: for each of the two variants
it gives the assumptions the JSON records and the Lean component of each —
`Plane.PointConfig` (body), `Plane.SeesUnlimited` (visibility),
`Plane.SeesTransparent` (opacity), `Plane.PlaneNoFaults` (faults),
`Schedule.IsAsync` / `Schedule.IsSSync` (scheduler), `Plane.OBLOT` (memory),
`Plane.NoAgreement` (frames), `Plane.NonRigidMove` (movement),
`Common.Multiplicity.none` (multiplicity), `Plane.DeterministicCompute`
(algorithm), `Plane.AnonymousRobots` (identifiers).  The axes that **no** variant
of the family records are listed there as well, together with the items that are
still **PENDING** and the layer that has to write them.

The **defaults** of the family are the values of the eleven axes of the model
*mobile robots in the plane*: the survey's `standard` values (those of the
variant `basic`) together with the level-`0` value of each axis the variant
leaves out (`memory = oblivious`, `frames = none`, `movement = non-rigid`,
`multiplicity = none`, `algorithm = deterministic`, `ids = anonymous`, and
`scheduler = async`).  They are `defaultAssumptions`, and the family **ignores no
axis**: the `ignore_axes` of `circle-formation.json` is the empty list, which is
`ignoredAxes` (`ignoredAxes_empty`).

---

## 4. What the model of the variant still needs

| variant | the missing component | it will come from |
|---|---|---|
| `basic` | the **model** of the variant: a `Formalization.Model` whose `assumptions` are `Claims.circle_formation.assumptions_basic`, whose `goal` and `Solves` are `Goal` (resp. `GoalBasic`), and whose `time` and `colours` are `EpochTime` and `Colours` | `MobilityMatters/Survey/CircleFormation/Basic.lean` (PENDING) |
| `ssync` | the **model** of the variant: a `Formalization.Model` whose `assumptions` are `Claims.circle_formation.assumptions_ssync`, whose `goal` and `Solves` are `Goal` (resp. `GoalSsync`), and whose `time` and `colours` are `CircleTime` and `Colours` | `MobilityMatters/Survey/CircleFormation/SSync.lean` (PENDING) |
| both | the **epoch index** of an asynchronous execution (the standard variant `basic` is asynchronous) | the model layer (`MobilityMatters/Plane/LCM.lean`) |
| both | the **smallest enclosing circle** and the **exclusive zones**, which the algorithms of [Flocchini2017Uniform] and [Defago2008NonUniform] use | the model layer |
| `ssync` | the reading of the two assumptions of [Defago2008NonUniform] that the JSON does not record (a common **chirality**, a bounded step length) | the model layer, or a second variant of the family |

The obligations need, on top of the model:

* the **precondition** that the robots start at **distinct** points: it is
  recorded in `Instance` and in `GoalFrom`, and the model has to say that the
  execution of the model starts at an injective configuration;
* for row 4: the two hidden assumptions of [Defago2008NonUniform] (see above).

---

## Hub task 179 audit (18-19 Nov 2026): basic, ssync

Contract approved with changes 18 Nov 2026 (E1: the family has no generated model; wiring is
planned hub task 352). Goal change (step 2, `Survey/CircleFormation/Goal.lean`): new
`GoalOnCircle` (eventually forever at distinct points of one fixed circle, robots may keep
moving), `goal_imp_goalOnCircle` PROVED, strict (`turnOnCircle`), `GoalSsync := GoalOnCircle`
([Defago2008NonUniform] Problem 3.2 p. 8 and Theorem 5.15 p. 20; [Defago2002Circle] p. 97, no
freezing); `GoalBasic = Goal` (frozen) unchanged; sanity pairs for both goals proved on
hand-built runs (model-level sanity deferred to #352). Rows (claims comments through
`formalize.py` VARIANT_NOTES, coordinator 2b):

- row 1, basic [Flocchini2017Uniform]: STATED ONLY (no model). Theorem 6.1 p. 76; the case
  n = 4 is cited from its reference [21], not proved there. Goal `Goal` (frozen).
- row 2, basic colours: tight 0, STATED ONLY (no model). Time: unknown.
- row 3, ssync [Defago2002Circle]: STATED ONLY (no model); goal `GoalOnCircle`; precondition
  capped step of one local unit (p. 98), not yet in the row; the source gives a proof sketch only
  ([Defago2008NonUniform] p. 3).
- row 4, ssync [Defago2008NonUniform]: STATED ONLY (no model); Theorem 5.15 p. 20 under chirality
  and a per-robot step cap (p. 6), not yet in the row; converges to a uniform circle, does not
  reach it.
- row 5, ssync colours: tight 0 (witness [Flocchini2017Uniform]), STATED ONLY (no model). Time:
  unknown; the rows read `Bound.finite` while `CircleTime`/`EpochTime` read the frozen `Goal`
  (#352 gives ssync a `GoalOnCircle` time reading).

Rows 3 and 4 are stronger than their sources until #352 states them as `ClaimOn` over the
preconditions; they must not be proved as stated. Survey-data batch: add the capped-step
assumption to the [Defago2002Circle] record (ruling R4).

## 5. References

* [Flocchini2017Uniform] Flocchini, Prencipe, Santoro, Viglietta. *Uniform
  formation of general robot configurations: the case of multiple points.*
  (The uniform circle formation of oblivious, disoriented robots in ASYNC; its
  Theorem 6.1 forms a uniform circle, hence a circle.)
* [Defago2002Circle] Défago, Cohen-Solria. *Circle formation: the case of
  multiple robots.* (The introductory result of the family, in SSYNC.)
* [Defago2008NonUniform] Défago, Souissi. *Circle formation: the case of
  multiple robots, with a maximum step length.* (Forms a circle and converges
  towards a uniform one; assumes a common chirality.)
* [Suzuki1999Formation] Suzuki, Yamashita. *Self-stabilizing formation of
  connected mobile agents.* (The Look–Compute–Move model of the family, and the
  remark that two robots on one point can never be separated.)

## Rows added 6 Nov 2026

| Obligation | Variant | Statement in words | Status |
|---|---|---|---|
| `obligation_Defago2002Circle_ssync_0` | `ssync` | The survey records circle formation [Defago2002Circle] with 0 colours, finite time. | PROVED (`SsyncSolver.obligation_Defago2002Circle_ssync_0_proved`), at the hand-written `model_ssync` (bound 26 Dec 2026) — **statement of our own by our own ASYNC program; stronger than the cited source, not a formalisation of its algorithm, step cap, chirality or convergence** — hub task 6903, accepted 24 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — no proof found for the generated obligation. |
| `obligation_Defago2008NonUniform_ssync_1` | `ssync` | The survey records circle formation [Defago2008NonUniform] with 0 colours, finite time. | PROVED (`SsyncSolver.obligation_Defago2008NonUniform_ssync_1_proved`), at the hand-written `model_ssync` (bound 26 Dec 2026) — **statement of our own by our own ASYNC program; stronger than the cited source, not a formalisation of its algorithm, step cap, chirality or convergence** — hub task 6903, accepted 24 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — no proof found for the generated obligation. |
| `obligation_Flocchini2017Uniform_basic_0` | `basic` | The survey records circle formation [Flocchini2017Uniform] with 0 colours, finite time. | PROVED (`BasicSolver.obligation_Flocchini2017Uniform_basic_0_proved`), at the hand-written `model_basic` (bound 26 Dec 2026) — **own program; implied by [Flocchini2017Uniform] Thm 6.1, not a formalisation of it (circle, not uniform circle; n = 1 outside the model)** — hub task 6903, accepted 24 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — no proof found for the generated obligation. |
| `obligation_optimal_colours_basic` | `basic` | the measure `colours` of the variant "Circle formation" is tight. No colours. | PROVED (`BasicSolver.obligation_optimal_colours_basic_proved`), at the hand-written `model_basic` (bound 26 Dec 2026) — **own program; implied by [Flocchini2017Uniform] Thm 6.1, not a formalisation of it (circle, not uniform circle; n = 1 outside the model)** — hub task 6903, accepted 24 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — no proof found for the generated obligation. |
| `obligation_optimal_colours_ssync` | `ssync` | the measure `colours` of the variant "Circle formation, SSYNC" is tight. No colours. | PROVED (`SsyncSolver.obligation_optimal_colours_ssync_proved`), at the hand-written `model_ssync` (bound 26 Dec 2026) — **statement of our own by our own ASYNC program; stronger than the cited source, not a formalisation of its algorithm, step cap, chirality or convergence** — hub task 6903, accepted 24 Dec 2026 (user instruction 18 Nov 2026: 'verify and proceed', 'accept and commit'). Earlier: STATED ONLY — no proof found for the generated obligation. |
