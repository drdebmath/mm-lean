module

public import MobilityMatters.Theorems.RingDeploymentOdd
public import MobilityMatters.Assemble.GraphRobots.Sanity
public import MobilityMatters.Survey.RingDeployment.Models.Oriented
public import MobilityMatters.Survey.RingDeployment.Models.Assumptions.Oriented

@[expose] public section

set_option linter.style.haveILetI false
set_option linter.unusedVariables false

/-!
# The obligations of the family `ring-deployment` over the repaired model

`MobilityMatters.Formalization.Claims` states, for the one variant of the survey's
problem *Ring deployment* ([Flocchini2008Deployment]), the result, the lower bound and
the optimality claim as propositions over **a model of the variant**.
`MobilityMatters.Survey.RingDeployment.Models` assembles that model -- the
`model_oriented` -- and checks that its assumptions are the ones the survey records
(`model_oriented_assumptions`).

This file discharges what the model of the variant can host, and it says exactly
which obligations it cannot settle -- with the **diagnosis** proved, so that the
verdict on each row is a theorem and not a remark.

**6 Nov 2026 (lane L6 of `proof/team-from-instance-plan.md`).**  The generated
`model_oriented` is now the team-from-instance model
`(Assemble.RingDeploymentTeam.assembleT axes_oriented goal_oriented).excluding startDistinct`:
the team and its start are the instance's, an algorithm is one rule run by that team and told
it (`d = L/k` known), the robot locates the others **in its own frame** (the blind *Look*
below is repaired), and starts with two robots on one point are excluded
([Flocchini2008Deployment] §3).  The generated rows are `ClaimT`, `QuestionT` and
`ColourComplexityIsT` on every team.  Everything from "The model of the variant" to the
section "The generated model" is about the **legacy** fixed-team model, now called
`legacy_oriented` (`Assemble.GraphRobots.assemble axes_oriented goal_oriented`), and records
why it was replaced; the theorem names that start with `model_oriented_` there are kept for
the tracker and refer to `legacy_oriented`.  The last section states the facts about the
generated model: its colour measure (`model_oriented_coloursAt`), the trivial lower half of
row 3 (`obligation_optimal_colours_oriented_lower_half_T`), and the degenerate sub-family of
one robot (`claimT_team_one`), which no longer discharges any row.

## The model of the variant

The model is the *assembled* model of the assembler
`MobilityMatters.Assemble.GraphRobots.assemble`, over the axes of the variant
`oriented` and the goal of the family (`Survey/RingDeployment/Goal.lean`):

* an **instance** is a `CircleInstance`: a circle of length `L > 0` and the
  **initial configuration the adversary chooses** (`CircleInstance.start`: the point
  every robot of a team of `k` robots stands on at the beginning).  The deployment of
  the survey is from an *arbitrary* configuration ([Flocchini2008Deployment], §3: "the
  `n` robots are initially distributed arbitrarily on the ring"), so the start is part
  of the **instance** and not of the program: the program of this family has no
  `initPos`, and the instances do not all share a start
  (`circle_instances_do_not_share_a_start` exhibits two instances of the same team
  with different, well-formed placements);
* an **algorithm** is a `CircleProgram` -- a Look-Compute-Move program for `k` robots
  on the circle, with the internal state of a robot and the distance it travels at
  each round.  The variant is **oblivious**, so an admissible algorithm has **one**
  colour and **one** state (`CircleAlgorithm.Admissible`);
* `M.Solves alg w` is `circleTask`: **every** execution the scheduler admits, from
  the placement of the instance, meets the goal of the family -- the robots stand at
  the points `x₀ + i·L/k`, one robot at each, and stay there;
* the **scheduler** axis is `async`, and its semantics is the one of the shared
  bridge (`Common/Async.lean`): an execution is admitted when its round schedule is
  **fair** and when it is the trace of a **fair asynchronous execution**
  (`Scheduler.holds`).  The *frozen* execution -- the one in which nobody is ever
  activated -- is **not** admitted (`Scheduler.frozen_not_admitted`), so the
  diagnosis of the previous version of this file is no longer available;
* `M.agents alg` is the number of robots of the program, `M.colours alg` is the
  number of colours of the light of the robots -- the variant is **oblivious**, so the
  measure is `0` for every algorithm of the model (`model_oriented_colours`) --
  `M.bits` is the memory of the program and `M.time` is `0` for every algorithm and
  every instance (`model_oriented_time`): the model measures no time at all.

## The diagnosis of the model: the *Look* of the circle is blind

The deployment protocols of the family -- the oriented-ring protocol of
[Flocchini2008Deployment] (§4, the protocol *Uniform Known*) and the **median
algorithm** of `MobilityMatters.Theorems.RingDeploymentOdd` (the "if" direction of
the report's Theorem 5, `proof/ring-deployment-unknown-d.md`) -- both compute the
action of a robot from **its own position among the others**: the first from the
**gap** to its clockwise neighbour, the second from its own **residue**
`ρ_i = x_i - i·d`.

The model cannot say that.  The *Look* of the circle
(`Assemble.GraphRobots.circleSystem`) is the whole configuration, indexed by the
robots, and it **ignores the robot that looks** (`circleView_blind`): a robot does
not know which of the points it sees is its own.  Two consequences follow, and both
are proved here.

1. **Every robot computes the same action** (`circleAction_common`): the robots have
   the same state -- the initial configuration gives them the same state and it
   stays equal (`allActive_states`) -- and they see the same view, so the distance
   they travel is the same for all of them.  A protocol that uses the robot's own
   gap is therefore **not a program of this model**.
2. **The team translates rigidly** (`step_all_active`, `allActive_diff`): in a round
   in which the whole team is activated -- a *fair* round schedule, which the
   asynchronous semantics admits (`togetherExecution_sched`) -- every robot moves by
   the same amount, so the **differences** between the positions of the robots never
   change.  The gaps of the configuration are therefore invariant, and a placement
   that is not uniform is never repaired.

The consequence is the theorem `no_deployment_of_two_or_more`: **no admissible
algorithm with a team of two robots or more meets the goal of the model in every
instance.**  The model cannot host the deployment of the survey.

The only teams that meet the goal of the model are the **degenerate** ones -- a team
of **at most one** robot: a single robot on a ring is trivially uniformly deployed,
and a program that never moves meets the goal in every instance
(`oneRobot_meets_the_goal`).  That is the same kind of vacuity as the "already
deployed, never moves" program of the previous version of this file, and it is
**not** recorded as a discharge: the rows of the family stay `STATED ONLY`.

## What the algorithms of the family give, and what they do not

* **The oriented-ring algorithm of [Flocchini2008Deployment]** -- exact self
  deployment on an **oriented** ring when the sensors know `d` -- is the *real
  content* of the variant `oriented`, and the model of the variant has the two
  preconditions it needs (the ring is oriented: the move of the circle is a
  displacement **clockwise**; and `d` is known: the program is told the length `L` and
  the number of robots, so it computes `d = L/k`).  It is nevertheless **not a
  program of the model**, because it uses the robot's own gap and the *Look* of the
  circle does not tell the robot its own position (`circleView_blind`).  The library
  therefore says **nothing** about the result of [Flocchini2008Deployment]: the
  theorems of this file are facts about the *model*, not about the survey.
* **The median algorithm of `MobilityMatters.Theorems.RingDeploymentOdd`** -- the
  "if" direction of the report's Theorem 5 -- gives exact deployment on the
  **unoriented** ring of odd `n`; its main theorem `median_algorithm_deploys` is
  **unconditional** in the model of that file (SSYNC, non-rigid moves, global frame;
  the ASYNC case and frame independence are not formalised), and it is stated in the model of that file (a configuration lifted
  to the line, `RingDeploymentOdd.Conf`), not in the model of the variant.  The
  family has **one** variant, the **oriented** one, so that theorem does not apply to
  `model_oriented` either; and the median algorithm is not a program of the model of
  the variant either, for the same reason as the protocol of [Flocchini2008Deployment]:
  it computes the target of a robot from **its own** index among the robots.

## What is discharged here

| obligation | status | where |
|---|---|---|
| `obligation_Flocchini2008Deployment_oriented_0` -- exact deployment is possible on the oriented ring, with `0` colours | **stated only**: the model cannot deploy two robots or more (`no_deployment_of_two_or_more`), and the only team that meets its goal is the degenerate team of one robot (`oneRobot_meets_the_goal`) | `no_deployment_of_two_or_more`, `oneRobot_meets_the_goal` |
| `obligation_lb_Flocchini2008Deployment_oriented_0` -- exact deployment is impossible (the **unoriented** ring) | **NOT STATED** (withdrawn, hub task 120): the precondition -- exact deployment *without* orientation, [Flocchini2008Deployment] Theorem 1 -- is not a value of the variant `oriented`, so the row is no longer generated; Theorem 1 is proved in the paper's model (oblivious sensors, even `n`) in `Survey/RingDeployment/UnorientedBridge.lean`. The legacy model does not satisfy the unfolded claim either (`question_fails_on_legacy_oriented`) | `UnorientedBridge.flocchini2008_theorem1`, `question_fails_on_legacy_oriented` |
| `obligation_optimal_colours_oriented` — the number of colours is tight at `0` | **PROVED over `model_oriented`** (hub task 119), with rigid moves and fair round scheduling (GR-async). `Uniform Known` attains the upper bound, and the lower bound is `0 ≤ c`. This file gives the legacy colour measure and lower half. | `ExactProtocolRows.obligation_optimal_colours_oriented`, `model_oriented_colours`, `obligation_optimal_colours_oriented_lower_half` |

The open question of the variant (`open_oriented_ring_deployment_0`) is a
comment in the claims file, since it names no measure the model can state; it is **not**
settled by this file -- the content is in the report `proof/ring-deployment-unknown-d.md`.

## What the proofs do *not* say

* the model measures **no time**, so nothing is said about the number of rounds the
  protocol of [Flocchini2008Deployment] needs;
* the **knowledge of `d`** -- the precondition of the exact deployment of the paper
  (§4.1, the protocol *Uniform Known*) -- is not an axis of the family, and the
  program of the model is told the length `L` and the number of robots `k` anyway
  (`CircleProgram.compute` takes them as arguments), so the model is *stronger* than
  the survey's model of the family on that point;
* the refutation of the claim of the survey is a fact about the **shape** of the
  model -- its *Look* does not tell a robot its own position -- and not a result about
  the survey.  It is therefore **not** recorded as `NEGATION PROVED`.

## References

* [Flocchini2008Deployment] Paola Flocchini, Giuseppe Prencipe, Nicola Santoro.
  *Self-deployment of mobile sensors on a ring.*  Theoretical Computer Science
  402(1):67-80, 2008 (ALGOSENSORS 2006).  §3 (the unoriented ring, Theorem 1: the
  impossibility of the exact deployment), §4 (the oriented ring with `d` known,
  Theorem 2 and the protocol *Uniform Known*).
* `proof/ring-deployment-unknown-d.md`: the report of the survey's open question for
  this family (Theorem 5, the median algorithm, and the parity characterisation).
-/

namespace MobilityMatters.Survey.RingDeployment.Proofs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.RingDeployment.Models
open MobilityMatters.Survey.RingDeployment

/-- **The legacy fixed-team model of the variant** (`Assemble.GraphRobots.assemble`, before
6 Nov 2026): the team is a measure of the program and the *Look* of the circle is blind.  The
generated `model_oriented` is now the team-from-instance model
(`Assemble.RingDeploymentTeam.assembleT`, with the source exclusion `startDistinct`); the
diagnosis below is about the legacy model, and it is why that model was replaced. -/
noncomputable abbrev legacy_oriented : Model := assemble axes_oriented goal_oriented
open MobilityMatters.Common
open MobilityMatters.Schedule

/-! ## The measures of the model -/

/-- **The colour measure of the model is `0`**: the robots of the variant are
oblivious, so they carry no light, whatever the program is. -/
theorem model_oriented_colours (alg : legacy_oriented.Algo) :
    legacy_oriented.colours alg = 0 := by
  rfl

/-- **The model measures no time**: the time of every algorithm in every instance is
`0`.  The model says nothing about the number of rounds the protocol of
[Flocchini2008Deployment] needs. -/
theorem model_oriented_time (alg : legacy_oriented.Algo) (w : legacy_oriented.World) :
    legacy_oriented.time alg w = 0 := by
  rfl

/-! ## The *Look* of the circle is blind: a robot does not know its own position -/

/-- **The position of an entity of the circle, as a point of the circle.**  The
positions of the circle are the points of `AddCircle L`; the helper makes the type of
the positions explicit, so that the arithmetic on them is the arithmetic of the
circle. -/
def circlePoint {L : ℝ} {n : ℕ} {C : Type*} (x : (circleSystem L n C).Pos) : AddCircle L := x

/-- **The *Look* of the circle does not depend on the robot that looks.**  The view
of the model is the whole configuration, indexed by the robots, and the robot that
looks is not told which of the points it sees is its own: `circleSystem.look` ignores
its third argument.

This is the obstruction that decides what the obligations of the family can mean
here.  The plane's own system (`Plane.planeSystem`, `Plane/LCM.lean`) does give the
robot its own position -- the `own` field of its snapshot -- but the circle's system
does not, and both the oriented-ring protocol of [Flocchini2008Deployment] and the
median algorithm of `MobilityMatters.Theorems.RingDeploymentOdd` need exactly that. -/
theorem circleView_blind {L : ℝ} {n : ℕ} {C : Type*} (adv : Unit)
    (c : Fin n → (AddCircle L × C)) (i j : Fin n) :
    (circleSystem L n C).look adv c i = (circleSystem L n C).look adv c j := rfl

/-- **The action of a robot on the circle**: the distance it travels **clockwise**,
computed from the view it has. -/
noncomputable def circleAction {L : ℝ} {c K : ℕ} (p : CircleProgram c K) (adv : Unit)
    (conf : Configuration (circleSystem L p.robots (Fin c)) (Fin K))
    (i : Fin p.robots) : ℝ :=
  ((p.toAlgorithm L).compute (conf i).2
    ((circleSystem L p.robots (Fin c)).look adv (fun k => (conf k).1) i)).2.2

/-- **Two robots with the same state compute the same action.**  They see the same
view (`circleView_blind`), and the *Compute* of the model is a function of the state
and of the view.

This is why the protocols of the family, which use the **own** gap of the robot, are
not programs of this model. -/
theorem circleAction_common {L : ℝ} {c K : ℕ} (p : CircleProgram c K) (adv : Unit)
    (conf : Configuration (circleSystem L p.robots (Fin c)) (Fin K))
    (i j : Fin p.robots) (hst : (conf i).2 = (conf j).2) :
    circleAction p adv conf i = circleAction p adv conf j := by
  have hv : ((circleSystem L p.robots (Fin c)).look adv (fun k => (conf k).1) i)
      = ((circleSystem L p.robots (Fin c)).look adv (fun k => (conf k).1) j) := rfl
  rw [circleAction, circleAction, hst, hv]

/-- **In a round in which the whole team is activated, every robot moves by the same
amount.**  The configuration is translated rigidly. -/
theorem step_all_active {L : ℝ} {c K : ℕ} (p : CircleProgram c K) (adv : Unit)
    (conf : Configuration (circleSystem L p.robots (Fin c)) (Fin K))
    (i : Fin p.robots) :
    circlePoint (step (circleSystem L p.robots (Fin c)) (p.toAlgorithm L)
      (Set.univ : Set (Fin p.robots)) adv conf i).1.1
      = circlePoint (conf i).1.1 + ((circleAction p adv conf i : ℝ) : AddCircle L) := by
  have hi : i ∈ (Set.univ : Set (Fin p.robots)) := Set.mem_univ i
  have h := step_active_position (circleSystem L p.robots (Fin c)) (p.toAlgorithm L)
    (Set.univ : Set (Fin p.robots)) adv conf (i := i) hi
  have hmove : circlePoint ((circleSystem L p.robots (Fin c)).move adv (fun j => (conf j).1) i
      (circleAction p adv conf i))
      = circlePoint (conf i).1.1 + ((circleAction p adv conf i : ℝ) : AddCircle L) := by
    rfl
  rw [h]
  exact hmove

/-! ## The execution in which the whole team acts in every round -/

/-- **The configurations of the execution in which the whole team is activated in
every round.** -/
noncomputable def allActiveConf {L : ℝ} {c K : ℕ} (p : CircleProgram c K) (adv : Unit)
    (c₀ : Configuration (circleSystem L p.robots (Fin c)) (Fin K)) :
    ℕ → Configuration (circleSystem L p.robots (Fin c)) (Fin K)
  | 0 => c₀
  | t + 1 => step (circleSystem L p.robots (Fin c)) (p.toAlgorithm L)
      (Set.univ : Set (Fin p.robots)) adv (allActiveConf p adv c₀ t)

/-- **The execution in which the whole team is activated in every round.**  It is the
execution of the adversary that activates everybody: its round schedule is fair, and
the asynchronous semantics admits it (`togetherExecution_sched`). -/
noncomputable def allActiveExecution {L : ℝ} {c K : ℕ} (p : CircleProgram c K)
    (c₀ : Configuration (circleSystem L p.robots (Fin c)) (Fin K)) :
    CircleProgram.Execution p L where
  conf := allActiveConf p () c₀
  sched := fun _ => Set.univ
  adv := fun _ => ()
  step_eq := by
    intro t
    rfl

/-- **The states of the robots stay equal.**  The initial configuration gives every
robot the same state, and the *Compute* of a robot is a function of its state and of
its view: two robots with the same state compute the same new state. -/
theorem allActive_states {L : ℝ} {c K : ℕ} (p : CircleProgram c K)
    (c₀ : Configuration (circleSystem L p.robots (Fin c)) (Fin K))
    (hstates : ∀ i j : Fin p.robots, (c₀ i).2 = (c₀ j).2)
    (t : ℕ) (i j : Fin p.robots) :
    ((allActiveExecution p c₀).conf t i).2 = ((allActiveExecution p c₀).conf t j).2 := by
  induction t with
  | zero => exact hstates i j
  | succ t ih =>
    have hstep : ∀ k : Fin p.robots,
        (allActiveExecution p c₀).conf (t + 1) k
          = step (circleSystem L p.robots (Fin c)) (p.toAlgorithm L)
            (Set.univ : Set (Fin p.robots)) () ((allActiveExecution p c₀).conf t) k := by
      intro k
      rfl
    rw [hstep i, hstep j]
    rw [step_active (circleSystem L p.robots (Fin c)) (p.toAlgorithm L)
      (Set.univ : Set (Fin p.robots)) () ((allActiveExecution p c₀).conf t) (i := i)
      (Set.mem_univ i)]
    rw [step_active (circleSystem L p.robots (Fin c)) (p.toAlgorithm L)
      (Set.univ : Set (Fin p.robots)) () ((allActiveExecution p c₀).conf t) (i := j)
      (Set.mem_univ j)]
    have hst := ih
    rw [hst]
    congr 1

/-- **The differences between the positions of the robots never change.**  In the
execution in which the whole team is activated, the team translates rigidly, so the
distance between two robots -- and in particular the **gaps** of the configuration --
is invariant. -/
theorem allActive_diff {L : ℝ} {c K : ℕ} (p : CircleProgram c K)
    (c₀ : Configuration (circleSystem L p.robots (Fin c)) (Fin K))
    (hstates : ∀ i j : Fin p.robots, (c₀ i).2 = (c₀ j).2)
    (t : ℕ) (i j : Fin p.robots) :
    circlePoint ((allActiveExecution p c₀).conf t i).1.1
      - circlePoint ((allActiveExecution p c₀).conf t j).1.1
    = circlePoint (c₀ i).1.1 - circlePoint (c₀ j).1.1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hstep : ∀ k : Fin p.robots,
        (allActiveExecution p c₀).conf (t + 1) k
          = step (circleSystem L p.robots (Fin c)) (p.toAlgorithm L)
            (Set.univ : Set (Fin p.robots)) () ((allActiveExecution p c₀).conf t) k := by
      intro k
      rfl
    rw [hstep i, hstep j]
    rw [step_all_active p () ((allActiveExecution p c₀).conf t) i]
    rw [step_all_active p () ((allActiveExecution p c₀).conf t) j]
    have hact : circleAction p () ((allActiveExecution p c₀).conf t) i
        = circleAction p () ((allActiveExecution p c₀).conf t) j :=
      circleAction_common p () ((allActiveExecution p c₀).conf t) i j
        (allActive_states p c₀ hstates t i j)
    rw [hact]
    rw [add_sub_add_right_eq_sub]
    exact ih

/-! ## The geometry of the ring: a uniform deployment has distinct robots -/

/-- **A number strictly between `0` and `L` is not zero on the circle of length `L`.** -/
theorem coe_ne_zero_of_mem {L : ℝ} (hL : 0 < L) {r : ℝ} (hr : 0 < r) (hrL : r < L) :
    (r : AddCircle L) ≠ 0 := by
  haveI : Fact (0 < L) := ⟨hL⟩
  intro h
  have h' := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := L) (a := 0) (x := r) (y := 0)
    ⟨hr.le, by linarith⟩ ⟨le_rfl, by linarith⟩).mp h
  linarith

/-- **The distance between two neighbours of a uniform deployment is not zero.** -/
theorem gap_ne_zero {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 2 ≤ n) :
    ((L / (n : ℝ)) : AddCircle L) ≠ 0 := by
  have h1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (0 : ℝ) < n := by positivity
  refine coe_ne_zero_of_mem hL (div_pos hL (by exact_mod_cast (by omega : (0 : ℕ) < n))) ?_
  rw [div_lt_iff₀ h2]
  nlinarith

/-- **A configuration in which all the robots stand at the same point is not a uniform
deployment.**  A uniform deployment of two robots or more puts them at distinct
points, one gap of `d = L/n` apart. -/
theorem not_uniform_of_together {L : ℝ} {n : ℕ} (hn : 2 ≤ n) (hL : 0 < L)
    {cfg : Fin n → AddCircle L} {x : AddCircle L} (hall : ∀ i, cfg i = x) :
    ¬ IsUniform L cfg := by
  rintro ⟨x₀, σ, hpos⟩
  have h1 : cfg (σ ⟨0, by omega⟩) = x₀ := by
    rw [hpos ⟨0, by omega⟩]
    simp
  have h2 : cfg (σ ⟨1, by omega⟩) = x₀ + ((L / (n : ℝ)) : AddCircle L) := by
    rw [hpos ⟨1, by omega⟩]
    simp
  have hx0 : x = x₀ := by
    rw [← hall (σ ⟨0, by omega⟩), h1]
  have hx1 : x = x₀ + ((L / (n : ℝ)) : AddCircle L) := by
    rw [← hall (σ ⟨1, by omega⟩), h2]
  rw [hx0] at hx1
  have hz : ((L / (n : ℝ)) : AddCircle L) = 0 := by
    have h' : x₀ + ((L / (n : ℝ)) : AddCircle L) = x₀ + 0 :=
      hx1.symm.trans (add_zero x₀).symm
    exact add_left_cancel h'
  exact (gap_ne_zero hL hn) hz

/-! ## The goal of the family, read on an execution -/

/-- **The goal of the family says that the configuration is a uniform deployment at
some round.**  This is the reading of `Specs.DeploysUniformly` used below. -/
theorem goal_isUniform {n : ℕ} {sys : System (Fin n)} {S : Type*}
    {alg : Algorithm sys S} (e : Execution sys alg) (L : ℝ) (hpos : sys.Pos = AddCircle L) :
    circleGoal e L hpos → ∃ T, IsUniform L (fun i => cast hpos ((e.conf T i).1.1)) := by
  intro h
  rcases h with ⟨T, x₀, σ, _, h⟩
  exact ⟨T, x₀, σ, h⟩

/-! ## The instance in which the adversary places all the robots at the same point -/

/-- **The instance in which the adversary places the whole team at the origin of the
circle of length one.**  It is a well-formed instance of the family: the circle is
not degenerate, and the placement is the adversary's. -/
noncomputable def togetherInstance : CircleInstance where
  L := 1
  hL := by norm_num
  start := fun _ _ => (0 : AddCircle (1 : ℝ))

/-- **The execution of the family in which the whole team acts in every round, from
the placement of the instance in which the adversary puts everybody at the same
point.** -/
noncomputable def togetherExecution {L : ℝ} {c K : ℕ} (p : CircleProgram c K)
    (hp : 0 < p.robots) (w : CircleInstance) : CircleProgram.Execution p w.L :=
  allActiveExecution p (w.initialConf ⟨c, K, p⟩)

/-- **The execution of the family starts at the placement of the instance.** -/
theorem togetherExecution_conf0 {L : ℝ} {c K : ℕ} (p : CircleProgram c K)
    (hp : 0 < p.robots) (w : CircleInstance) :
    (togetherExecution (L := w.L) p hp w).conf 0 = w.initialConf ⟨c, K, p⟩ := rfl

/-- **The execution in which the whole team acts in every round is admitted by the
scheduler of the variant.**  The `async` value of the *scheduler* axis admits the
executions whose round schedule is **fair** and that are the trace of a **fair
asynchronous execution** (`Scheduler.holds`): activating the whole team in every
round is fair, and the asynchronous expansion of the execution is a fair asynchronous
execution (`AsyncRun.of_fair`).

This is the replacement of the *frozen* execution of the previous version of this
file: the frozen execution is **not** admitted any more
(`Scheduler.frozen_not_admitted`), but the execution in which everybody acts at once
is. -/
theorem togetherExecution_sched {L : ℝ} {c K : ℕ} (p : CircleProgram c K)
    (hp : 0 < p.robots) (w : CircleInstance) :
    Scheduler.holds axes_oriented.scheduler (togetherExecution (L := w.L) p hp w) := by
  haveI : Nonempty (Fin p.robots) := ⟨⟨0, hp⟩⟩
  have hfair : (togetherExecution (L := w.L) p hp w).sched.Fair := by
    intro a t
    exact ⟨t, le_rfl, Set.mem_univ a⟩
  exact ⟨by exact hfair, AsyncRun.of_fair _ hfair⟩

/-- **The execution in which the whole team acts in every round does not meet the
goal of the family.**  The team translates rigidly, so the robots that the adversary
placed at the same point stay at the same point, and a configuration in which all the
robots stand at the same point is not a uniform deployment. -/
theorem togetherExecution_not_goal {c K : ℕ} (p : CircleProgram c K)
    (hp0 : 0 < p.robots) (hp2 : 2 ≤ p.robots) (w : CircleInstance)
    (hall : ∀ i : Fin p.robots, w.start p.robots i = w.start p.robots ⟨0, by omega⟩) :
    ¬ circleGoal (togetherExecution (L := w.L) p hp0 w) w.L rfl := by
  intro hgoal
  -- at the beginning, every robot of the team stands at the origin
  have hstart : ∀ i : Fin p.robots,
      (w.initialConf ⟨c, K, p⟩ i).1.1 = w.start p.robots i := by
    intro i
    rfl
  -- the states of the robots are equal
  have hstates : ∀ i j : Fin p.robots,
      (w.initialConf ⟨c, K, p⟩ i).2 = (w.initialConf ⟨c, K, p⟩ j).2 := by
    intro i j
    rfl
  -- the differences never change
  have hdiff : ∀ (t : ℕ) (i j : Fin p.robots),
      circlePoint ((togetherExecution (L := w.L) p hp0 w).conf t i).1.1
        - circlePoint ((togetherExecution (L := w.L) p hp0 w).conf t j).1.1 = 0 := by
    intro t i j
    have h := allActive_diff p (w.initialConf ⟨c, K, p⟩) hstates t i j
    have h' : circlePoint ((allActiveExecution p (w.initialConf ⟨c, K, p⟩)).conf t i).1.1
        - circlePoint ((allActiveExecution p (w.initialConf ⟨c, K, p⟩)).conf t j).1.1
        = circlePoint (w.initialConf ⟨c, K, p⟩ i).1.1
          - circlePoint (w.initialConf ⟨c, K, p⟩ j).1.1 := h
    rw [hstart, hstart] at h'
    rw [hall i, hall j] at h'
    simpa [togetherExecution] using h'
  -- the goal says that the configuration is uniform at some round
  obtain ⟨T, hIs⟩ := goal_isUniform (togetherExecution (L := w.L) p hp0 w) w.L rfl hgoal
  -- all the robots stand at the same point at that round
  have hsame : ∀ i j : Fin p.robots,
      circlePoint ((togetherExecution (L := w.L) p hp0 w).conf T i).1.1
        = circlePoint ((togetherExecution (L := w.L) p hp0 w).conf T j).1.1 := by
    intro i j
    exact sub_eq_zero.mp (hdiff T i j)
  have hnot : ¬ IsUniform w.L (fun i => circlePoint ((togetherExecution (L := w.L) p hp0 w).conf T i).1.1) := by
    refine not_uniform_of_together
      (x := circlePoint ((togetherExecution (L := w.L) p hp0 w).conf T ⟨0, by omega⟩).1.1)
      hp2 w.hL (fun i => ?_)
    exact hsame i ⟨0, by omega⟩
  exact hnot hIs

/-! ## No team of two robots or more meets the goal of the model -/

/-- **No admissible algorithm with a team of two robots or more meets the goal of the
model in every instance.**  The adversary places the whole team at the same point and
activates everybody in every round; the team then translates rigidly, and the goal is
never met.

This is the diagnosis of the model: the *Look* of the circle does not tell a robot
its own position (`circleView_blind`), so the oriented-ring protocol of
[Flocchini2008Deployment] -- in which each robot uses **its own** gap -- is not a
program of the model, and no other program can do the job either. -/
theorem no_deployment_of_two_or_more {alg : legacy_oriented.Algo}
    (h : 2 ≤ alg.1.program.robots) :
    ¬ legacy_oriented.Solves alg togetherInstance := by
  intro htask
  refine togetherExecution_not_goal alg.1.program (by omega) h togetherInstance ?_ ?_
  · intro i
    rfl
  · exact htask (togetherExecution (L := togetherInstance.L) alg.1.program (by omega) togetherInstance) rfl
      (togetherExecution_sched (L := togetherInstance.L) alg.1.program (by omega) togetherInstance)

/-- **No admissible algorithm of the model with a team of two robots or more meets the
goal of the model in every instance.** -/
theorem model_oriented_no_deployment :
    ∀ alg : legacy_oriented.Algo, 2 ≤ alg.1.program.robots →
      ∃ w : legacy_oriented.World, ¬ legacy_oriented.Solves alg w := by
  intro alg h
  exact ⟨togetherInstance, no_deployment_of_two_or_more h⟩

/-! ## The degenerate team of one robot -/

/-- **The program of a team of one robot that never moves.**  A single robot on a
ring is trivially uniformly deployed, so a program that never moves meets the goal of
the model in every instance.  This is the **degenerate** witness of the family: it
says nothing about the deployment of `n` robots, which is the content of
[Flocchini2008Deployment]. -/
noncomputable def oneRobotProgram : CircleProgram 1 1 where
  robots := 1
  init := 0
  initLight := 0
  compute := fun _ _ _ _ => (0, 0, 0)
  stopped := fun _ => True
  staysWhenStopped := by
    intro L n s v _
    refine ⟨Fin.ext (by omega), rfl⟩

/-- **The algorithm of the team of one robot.** -/
noncomputable def oneRobotAlgorithm : CircleAlgorithm where
  colours := 1
  states := 1
  program := oneRobotProgram

/-- **The algorithm of the team of one robot is admissible for the axes of the
variant**: the robots are oblivious, so the program has one colour and one state. -/
theorem oneRobotAlgorithm_admissible :
    oneRobotAlgorithm |>.Admissible axes_oriented := by
  refine ⟨?_, ?_, rfl⟩
  · intro _
    exact ⟨rfl, rfl⟩
  · intro _
    exact Nat.succ_le_succ (Nat.zero_le _)

/-- **A program that never moves changes nothing.** -/
theorem step_of_noMove {L : ℝ} {p : CircleProgram 1 1}
    (hmove : ∀ (L : ℝ) (n : ℕ) (s : Fin 1) (v : CircleView L n),
      (p.compute L n s v).2.2 = 0)
    (active : Set (Fin p.robots)) (adv : Unit)
    (c : Configuration (circleSystem L p.robots (Fin 1)) (Fin 1)) :
    step (circleSystem L p.robots (Fin 1)) (p.toAlgorithm L) active adv c = c := by
  funext i
  unfold step
  split
  · next hi =>
    simp only [circleSystem, CircleProgram.toAlgorithm]
    have hout : (p.compute L p.robots (c i).2 (Finset.univ, fun j => (c j).1.1)).2.2 = 0 := by
      exact hmove L p.robots (c i).2 _
    rw [hout]
    refine Prod.ext ?_ ?_
    · refine Prod.ext ?_ ?_
      · simp
      · exact Fin.ext (by omega)
    · exact Fin.ext (by omega)
  · next hi => rfl

/-- **The configuration of an execution of a program that never moves never
changes.** -/
theorem noMove_conf_const {L : ℝ} (p : CircleProgram 1 1)
    (hmove : ∀ (L : ℝ) (n : ℕ) (s : Fin 1) (v : CircleView L n),
      (p.compute L n s v).2.2 = 0)
    (e : CircleProgram.Execution p L) (t : ℕ) : e.conf t = e.conf 0 := by
  have key : ∀ t, e.conf t = e.conf 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have hstep : step (circleSystem L p.robots (Fin 1)) (p.toAlgorithm L)
          (e.sched t) (e.adv t) (e.conf t) = e.conf t := by
        exact step_of_noMove (p := p) hmove (e.sched t) (e.adv t) (e.conf t)
      rw [e.step_eq t, hstep]
      exact ih
  exact key t

/-- **The team of one robot meets the goal of the family in every instance.**  A single
robot on a ring is trivially uniformly deployed, and the program never moves.

This is the **degenerate** witness: it is why the generated obligation of the family
is provable over the model, and it is why that obligation is **not** recorded as a
discharge of the survey's row. -/
theorem oneRobot_meets_the_goal' (w : CircleInstance) :
    circleTask axes_oriented oneRobotAlgorithm w := by
  intro e h0 hsched
  haveI : NeZero oneRobotAlgorithm.program.robots := ⟨by
    simp [oneRobotAlgorithm, oneRobotProgram]⟩
  have hconst : ∀ t, e.conf t = e.conf 0 := by
    intro t
    exact noMove_conf_const oneRobotProgram (fun L n s v => rfl) e t
  -- the goal of the family, on the positions of the execution
  have hgo : MobilityMatters.Specs.DeploysUniformly w.L
      (fun t i => circlePoint (e.conf t i).1.1) := by
    refine ⟨0, circlePoint (e.conf 0 0).1.1, Equiv.refl (Fin oneRobotAlgorithm.program.robots), ?_, ?_⟩
    · intro t _
      funext i
      show circlePoint (e.conf t i).1.1 = circlePoint (e.conf 0 i).1.1
      exact congrArg (fun x => (x i).1.1) (hconst t)
    · intro i
      have hi : (i : Fin oneRobotAlgorithm.program.robots) = 0 := by
        have hlt : i.val < oneRobotAlgorithm.program.robots := i.isLt
        have h1 : oneRobotAlgorithm.program.robots = 1 := rfl
        apply Fin.ext
        show i.val = 0
        omega
      subst hi
      have hσ : Equiv.refl (Fin oneRobotAlgorithm.program.robots) 0 = 0 := rfl
      rw [hσ]
      simp [oneRobotAlgorithm, oneRobotProgram]
  exact hgo

/-- **The team of one robot meets the goal of the model in every instance.** -/
theorem oneRobot_meets_the_goal (w : legacy_oriented.World) :
    legacy_oriented.Solves ⟨oneRobotAlgorithm, oneRobotAlgorithm_admissible⟩ w :=
  oneRobot_meets_the_goal' w

/-! ## The lower bound of the survey: the model does not state it -/

/-- **The claim of the survey holds in the model of the variant, with any bound on
the colours**: the degenerate team of one robot meets the goal of the family in every
instance.  This is what the lower bound of the survey -- which is about the
**unoriented** ring -- would deny, so the model does not state it. -/
theorem claim_of_the_one_robot_team :
    Claim legacy_oriented Bound.finite Bound.finite Bound.finite Bound.finite := by
  refine ⟨⟨oneRobotAlgorithm, oneRobotAlgorithm_admissible⟩, trivial, trivial, trivial,
    trivial, ⟨circleInstanceOne, trivial⟩, ?_⟩
  intro w _
  exact oneRobot_meets_the_goal w

/-- **The lower bound of [Flocchini2008Deployment] does not hold in the model of the
variant**, and this is not a result about the survey.

The lower bound the survey records is the impossibility of the exact deployment on the
**unoriented** ring ([Flocchini2008Deployment], Theorem 1), and the family has one
variant only: the **oriented** one.  The model of the variant is therefore not the
model of that claim.  In the model the claim of the survey does hold -- through the
degenerate team of one robot (`oneRobot_meets_the_goal`) -- so the lower bound does
not hold there.

The generated row `obligation_lb_Flocchini2008Deployment_oriented_0` was **withdrawn by hub
task 120** (17 Nov 2026): its precondition, the unoriented ring, is not a value of the
variant, so it is NOT STATED; Theorem 1 itself is proved in the paper's model in
`Survey/RingDeployment/UnorientedBridge.lean`.  This theorem was
`obligation_lb_Flocchini2008Deployment_oriented_0_not_stated`; it now states the withdrawn
row's proposition unfolded, with the same proof.  It is a fact about the legacy model, not a
result about the survey. -/
theorem question_fails_on_legacy_oriented :
    ¬ QuestionT legacy_oriented Bound.finite Bound.finite Bound.finite Bound.finite := by
  intro h
  exact h (Claim.claimT_finite (fun _ _ => rfl) claim_of_the_one_robot_team)

/-! ## The optimality of the number of colours -/

/-- **The colour measure of the model is `0` for every algorithm**: the robots of the
variant are oblivious, so they carry no light.  This is the **lower** half of the
tightness the survey records -- no algorithm of the model uses fewer than `0`
colours -- and it is trivial.

The **upper** half -- some algorithm with `0` colours meets the goal of the family in
every instance -- is only witnessed by the degenerate team of one robot
(`oneRobot_meets_the_goal`), which says nothing about the deployment of `n` robots.
The row of the tightness therefore stays `STATED ONLY`. -/
theorem obligation_optimal_colours_oriented_lower_half :
    ∀ alg : legacy_oriented.Algo,
      (∀ w : legacy_oriented.World, legacy_oriented.admits alg w → legacy_oriented.Solves alg w) →
        0 ≤ legacy_oriented.colours alg := by
  intro alg _
  exact (model_oriented_colours alg).le

/-! ## The generated model (6 Nov 2026): one rule for every team, Locate in the robot's frame

`model_oriented` is `(Assemble.RingDeploymentTeam.assembleT axes_oriented goal_oriented).excluding
startDistinct`: the team is the instance's, an algorithm is **one** rule run by that team and
told it (so `d = L/k` is known, the precondition of Theorem 2), the robot locates the others
in its own frame (it stands at `0`; the repair of the blind *Look* above), and the starts with
two robots on one point are excluded ([Flocchini2008Deployment] §3).  The rows are faithful
statements over it, and none is discharged: the protocol *Uniform Known* is not formalised.
The one-robot witness of the legacy model no longer discharges a row, since a row asks for one
rule for every team; it meets only the sub-family `exact 1` (`claimT_team_one`). -/

section Generated

open MobilityMatters.Assemble.RingDeploymentTeam

/-- **The colours of a rule of the generated model are `0` on every instance** (oblivious). -/
theorem model_oriented_coloursAt (u : model_oriented.Algo) (w : model_oriented.World) :
    model_oriented.coloursAt u w = 0 :=
  assembleT_coloursAt_oblivious axes_oriented goal_oriented rfl u w

/-- **Row 3, the lower half, in the generated model** (trivial: every count is at least `0`).
The upper half is the claim of row 1 with `0` colours, which needs the protocol. -/
theorem obligation_optimal_colours_oriented_lower_half_T :
    ∀ (u : model_oriented.Algo) (C : ℕ), (∃ w, Covers model_oriented .finite C u w) →
      (∀ w, Covers model_oriented .finite C u w → model_oriented.Solves u w) →
      ∃ w, Covers model_oriented .finite C u w ∧ 0 ≤ model_oriented.coloursAt u w :=
  fun _ _ ⟨w, hw⟩ _ => ⟨w, hw, Nat.zero_le _⟩

/-- **The sub-family of one robot** (degenerate; **not** a discharge of row 1, which is on
every team): the rule that never moves meets the goal, with `0` colours, on every admitted
instance of one robot. -/
theorem claimT_team_one :
    ClaimT model_oriented (Bound.exact 1) (Bound.atMost (fun _ => 0)) .finite .finite := by
  refine ⟨⟨idleRule, idleRule_admissible _⟩, 0,
    ⟨⟨1, one_pos, 1, le_rfl, fun _ => 0⟩,
      ⟨⟨rfl, trivial⟩, fun a b _ => Subsingleton.elim (α := Fin 1) a b⟩, rfl⟩,
    fun w _ => (model_oriented_coloursAt _ w).le, trivial, trivial, ?_⟩
  intro w hw
  exact ⟨⟨rfl, idle_solves_team_one axes_oriented w hw.2⟩, hw.1.2⟩

end Generated

end MobilityMatters.Survey.RingDeployment.Proofs
