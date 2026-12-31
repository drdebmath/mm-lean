# `flocking` — the goal layer, and the status of the family's obligations

**Family:** `flocking` — 1 variant, 2 obligations
(`data/problems/flocking.json`; the obligations are the
`Claims.flocking.obligation_…` definitions of
`MobilityMatters/Formalization/Claims.lean`, namespace `flocking`).
The survey records no lower bound and no open question for this family; the
**optimality** of the measure `time` is recorded as *unknown*, and the generator
therefore states no proposition for it.
**Goal layer:** `MobilityMatters/Survey/Flocking/Goal.lean`
(module `MobilityMatters.Survey.Flocking`).

**Status of this file:** the *goal* of the family and its *measures* are now fixed
in Lean, once, together with the readings the survey's statement and the paper's
definitions ask for; the *model* of the variant, and therefore every obligation,
is still missing.

---

## 1. What the goal layer gives

The family has **one** variant, `basic`, and therefore **one** goal definition,
`Goal`; the other definitions are the *readings* of that goal.

| Lean declaration | signature | the reading |
|---|---|---|
| `Goal` | `{n : ℕ} → (ℕ → Plane.Config n) → (ℕ → Plane.P) → (Fin n → Plane.P) → Prop` | the formation is kept **exactly**: the robot `i` is at the point `ℓ t + F i` in the round `t`, the offsets `F i` being the **slots** of the formation. This is the specification of the family, `Specs.Flocks`, tagged `-- problem: flocking`, reused and not restated |
| `GoalApprox` | `{n : ℕ} → ℝ → (ℕ → Plane.Config n) → (ℕ → Plane.P) → (Fin n → Plane.P) → Prop` | the **approximate** formation: every robot is within the distance `ε` of its slot — the survey's "keeping *(approximately)* a given formation" |
| `GoalSafe` | `{n : ℕ} → ℝ → (ℕ → Plane.Config n) → (ℕ → Plane.P) → (Fin n → Plane.P) → Prop` | the statement of the family read literally: the approximate formation **and** no collision |
| `NoCollision` | `{n : ℕ} → (ℕ → Plane.Config n) → Prop` | the **collision** condition: the fleet is a *configuration* — a set of distinct points — so no two robots are at the same position at the same time |
| `Collision` | `{n : ℕ} → (ℕ → Plane.Config n) → ℕ → Fin n → Fin n → Prop` | a single collision: two robots at the same position in the same round |
| `KeepsFormation` | `{n : ℕ} → (ℕ → Plane.Config n) → (ℕ → Plane.P) → (Fin n → Plane.P) → ℕ → Prop` | the predicate of the time measure: the formation is kept from the round `T` on |
| `Formation` | `ℕ → Type` | the **formation**: the **leader**, and the **slot** of every robot as an offset from the leader; the leader's own slot is the origin |
| `Formation.DistinctSlots` | `{n : ℕ} → Formation n → Prop` | no two robots share a slot — the condition that makes the formation collision-free when it is kept exactly |
| `Formation.radius` | `{n : ℕ} → Formation n → ℝ → Prop` | a bound on the distance from the leader to the slots: the radius `R_F` of [Gervasi2004Flocking], Definition 1, which enters the *preconditions* of §3.2 |
| `Formation.followers` | `{n : ℕ} → Formation n → Finset (Fin n)` | the **followers** of the formation: every robot but the leader |
| `Instance` | `ℕ → Type` | an instance of the family: the start, and the formation; the path of the leader is *not* part of it |
| `Instance.goal` | `{n : ℕ} → Instance n → (ℕ → Plane.Config n) → (ℕ → Plane.P) → Prop` | the goal of an instance: the run starts at the configuration of the instance and keeps the formation |
| `LeaderAt` | `{n : ℕ} → (ℕ → Plane.Config n) → (ℕ → Plane.P) → Fin n → Prop` | the **leader** of a run: the robot whose path is the path `ℓ` |
| `ExecGoal` | `{n : ℕ} → {sys : Common.System (Fin n)} → {S} → {alg : Common.Algorithm sys S} → Execution sys alg → (ℕ → Plane.P) → (Fin n → Plane.P) → (sys.Pos = Plane.P) → Prop` | the goal of the family, read on an **execution** of a Look–Compute–Move system whose positions are points of the plane |
| `execPositions` | `{ι} → {sys} → {S} → {alg} → Execution sys alg → ℕ → ι → sys.Pos` | the run of an execution: the positions of the entities, round by round |

The **measures** of the family (`data/problems/flocking.json`, `measures`):

| Lean declaration | signature | the measure |
|---|---|---|
| `FlockingTime` | `{n : ℕ} → (c : ℕ → Plane.Config n) → (ℓ : ℕ → Plane.P) → (F : Fin n → Plane.P) → (∃ T, KeepsFormation c ℓ F T) → ℕ` | the survey's `time`: the first round from which the formation is kept (rounds, for the round-based schedulers) |
| `Colours` | `Plane.LightModel → ℕ → ℕ` | the survey's `colours`: the number of colours of the light of each robot, `0` for the oblivious robots of the family |

### What is proved there

* the goal of the family **is** the specification `Specs.Flocks`
  (`goal_iff_flocks`), and it is the temporal goal "from some round on the
  formation is kept" (`goal_iff_keepsFormation`);
* the **readings are ordered**: `goal_imp_goalApprox` (the exact formation is the
  approximate one with error `0`), `goalApprox_zero_imp_goal` (the approximate one
  with error `0` is the exact one), `goal_imp_noCollisionFrom` and
  `goal_imp_goalSafe` (the exact formation with **distinct slots** is a safe
  flock), `goalSafe_zero_imp_goal`, `goalApprox_zero_imp_goalSafe`;
* the goal says where the **leader** is: `goal_imp_leaderAt`,
  `Instance.leaderAt_of_goal`; the leader is not one of its own followers:
  `Formation.leader_not_follower`;
* the **measures**: `flockingTime_spec`, `flockingTime_le`,
  `flockingTime_eq_zero` (the flocking time is the first round from which the
  formation is kept); `colours_oblivious` (the colour measure is `0` without a
  light) and `colours_of_light`;
* **non-vacuity, for every goal**: `goal_trivialRun`, `goalApprox_trivialRun`,
  `goalSafe_trivialRun` (a leader that stands still and a follower one unit to
  the east of it), and `not_goal_togetherRun`, `not_goalApprox_togetherRun`,
  `not_goalSafe_togetherRun`, `not_noCollision_togetherRun` (two robots at the
  same point neither keep the formation nor avoid a collision); the trivial
  flock has no collision: `noCollision_trivialRun`;
* the **defaults** of the family: `defaultAssumptions` (the assumptions of the
  standard variant `basic`), `basicAssumptions`, `ignoredAxes` (the family
  ignores no axis), `planeDefaults` (the level-0 value of every axis of the
  model), checked against the generated file by
  `basicAssumptions_agrees_with_claims` and
  `defaultAssumptions_agrees_with_claims`, and every axis has a value in them
  (`basicAssumptions_has_every_axis`).

All the declarations depend only on `propext`, `Classical.choice` and
`Quot.sound` (`#print axioms`, checked).

### What the goal layer does **not** give

* the **model** of the variant `basic`, `model_basic : Formalization.Model`, in
  `MobilityMatters/Survey/Flocking/Basic.lean`;
* the **assembler of the plane**, from which the models of the variants are
  built: PENDING, `MobilityMatters/Assemble/Plane.lean`;
* the **epoch measure** of the asynchronous scheduler — the scheduler the family
  assumes — and the relation between the rounds of the engine and the epochs of
  the schedule: PENDING, `MobilityMatters/Common/Goals.lean` and
  `MobilityMatters/Plane/LCM.lean`;
* the **D-distance** of [Gervasi2004Flocking], Definition 2 (the degree of success
  of a flock, minimised over the matchings of the robots to the slots) and the
  **undirected target** of Definition 3 (the pattern translated *and rotated*):
  PENDING, `MobilityMatters/Specs/Plane.lean`.  The specification of the family
  fixes the orientation of the pattern and the assignment of the robots to the
  slots.

---

## 2. The obligations, one row each

`PENDING model` means: the obligation cannot be stated over a concrete model
yet, because the model of its variant does not exist.  (This file never writes
*STATED ONLY*: the obligations of this family are not merely stated, they are
not yet stateable.)

| # | variant | obligation (`Claims.flocking.…`) | kind | paper | the bounds of the survey | goal (Lean) | status | note |
|---|---|---|---|---|---|---|---|---|
| 1 | `basic` | `obligation_Gervasi2004Flocking_basic_0` | `Claim` | [Gervasi2004Flocking] | time: finite; colours: 0 | `Goal` (the *approximate* reading `GoalApprox ε` is the one the paper's result is about — see the note) | PENDING model | the model of the variant does not exist; the **epoch** measure of the asynchronous scheduler is PENDING (`MobilityMatters/Common/Goals.lean`); the paper's *exact* variants are not solvable in its model (§3.1), and its result is about the *approximate* ones under the conditions of §3.2, so the **speed conditions** are a precondition of this obligation |
| 2 | `basic` | `obligation_optimal_colours_basic` | `ColourComplexityIs` | — | colours: tight (no colours) | `Goal` | PENDING model | the model of the variant does not exist; the colour measure is `Survey.Flocking.Colours`, which is `0` for the oblivious robots of the family |

The survey records the **optimality** of the measure `time` of the variant as
*unknown* ("—"), so the generator states no proposition for it; there is no row
for it here.

---

## 3. The assumptions of the variant, and where they are realised

The full table is in the docstring of
`MobilityMatters/Survey/Flocking/Goal.lean`: for the variant `basic` it gives
the assumptions the JSON records (`body = point`, `visibility = unlimited`,
`opacity = transparent`, `faults = none`) and the Lean component of each —
`Plane.PointConfig` (body), `Plane.SeesUnlimited` (visibility),
`Plane.SeesTransparent` (opacity), `Plane.PlaneNoFaults` (faults),
`Schedule.IsAsync` (scheduler), `Plane.OBLOT` (memory), `Plane.NoAgreement`
(frames), `Plane.NonRigidMove` (movement), `Common.Multiplicity.none`
(multiplicity), `Plane.DeterministicCompute` (algorithm),
`Plane.AnonymousRobots` (identifiers) — together with the goal `Goal`.

The axes the JSON does not record for the variant take the level-0 value of the
axis (`planeDefaults`); those values are also the model of
[Gervasi2004Flocking] itself: the vehicles are asynchronous, memoryless,
without a common coordinate system, without direct communication, with
non-rigid moves, deterministic and anonymous (§2 of that paper).  The family
**ignores no axis** (`data/problems/flocking.json`, `ignore_axes` is the empty
list).

---

## 4. Notes for the main session

* **Count.** `Claims.flocking` contains **2** obligations: one result and one
  optimality claim; there is no lower bound and no open question for this
  family.  The row of `verify/survey/STATUS.md` for this family says `1`
  variant and `2` obligations, which agrees.
* **The module is not imported by `MobilityMatters.lean`** (that file is not this
  worker's to edit), so the progress page will show the goal file as *written*
  but not yet *in the library*.
* **A caveat on the recorded result.** The survey records the result of
  [Gervasi2004Flocking] with the time measure "finite" and the note "the exact
  assumptions and guarantees were not read in the paper".  The paper itself
  distinguishes four variants of the flocking problem (§3.1, Definitions 5–7)
  and observes that "the exact flocking variants cannot be solved in our model",
  because the leader moves continuously while the followers observe only at
  discrete times; the results it proves are about the two *approximate*
  variants, under the conditions of §3.2 on the speeds of the leader and of the
  followers (`v_L < min_i v_f`, `v_L + ω_L · R_P < min_i v_f`, and a bound on the
  time spent in a Move).  The goal layer therefore provides both readings —
  `Goal` (exact) and `GoalApprox ε` (approximate) — and the *model* layer has to
  say which of them the recorded claim is about; the speed conditions are
  **preconditions** of the obligation, not assumptions of the variant.
* **The next step for this family** is the model layer: one
  `MobilityMatters/Survey/Flocking/Basic.lean`, with
  `model_basic : Formalization.Model`,
  `assumptions := Claims.flocking.assumptions_basic`, and the `Solves` predicate
  reading the goal of this file.

[Gervasi2004Flocking]: https://doi.org/10.1016/j.dam.2003.11.010

## Rows added 6 Nov 2026

| Obligation | Variant | Statement in words | Status |
|---|---|---|---|
| `obligation_Gervasi2004Flocking_basic_0` | `basic` | The survey records flocking [Gervasi2004Flocking] with 0 colours, finite time. | NOT STATED (hub task 253, ruling of 18 Nov 2026): the source has no theorem; §5 p.337 "does not guarantee convergence" (`RESULT_NOT_STATED`); the variant has no model (E1). |
| `obligation_optimal_colours_basic` | `basic` | the measure `colours` of the variant "Oblivious robots following a leader" is tight. No colours. | NOT STATED (hub task 253, ruling of 18 Nov 2026): 0 colours is the OBLOT assumption (`colours_oblivious`), not an optimality result (`OPTIMALITY_NOT_STATED`). |

## Audit #253: `basic` (18-19 Nov 2026)

Hub task 253 (tirthankar), contract approved 18 Nov 2026; coordinator step 2b 19 Nov 2026.
Result [Gervasi2004Flocking]: NOT STATED. The source is algorithmic with simulations; sect. 5 p.337 "does not guarantee convergence". Colours: NOT STATED; 0 colours = OBLOT (`colours_oblivious`). Time: unknown. Model: PENDING (E1: no model of the variant exists; every former row quantified over an arbitrary `Model`). Report-only: exact flocking "cannot be solved in our model" (p.329, asserted); non-lb-symmetric patterns not formable by a deterministic algorithm (sect. 6.3 p.341, sketch). The goal-layer docstring (`Survey/Flocking/Goal.lean`, "The audit of hub task 253") records G1 (the main `Goal` is exact fixed-slot flocking; the paper's target is `D(E,T) <= eps`, Defs 2-7), K1 (common unit of length), K2 (pattern as input) and the leader as an adversarial trajectory. Survey-data correction pending (survey batch): role "best" with time "finite" overstates the source.
