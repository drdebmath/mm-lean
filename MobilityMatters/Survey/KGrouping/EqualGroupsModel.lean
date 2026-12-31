module

public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Assumptions.Family.KGrouping.CrashGoal
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Compass
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.Strong
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.Crash
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Formalization.Claims.KGrouping.EqualGroups
public import MobilityMatters.Survey.KGrouping.FormedFrom

@[expose] public section

/-!
# The model of `k-grouping/equal-groups` (hub task #6837)

HAND-WRITTEN leaf model.  It is composed from the parts of the plane engine, with the crash goal of
hub task #391 (`Family/KGrouping/CrashGoal.lean`); only its time and its colours are set here.

**Source.** [Efrima2009Partition] Proposition 2.7 (p. 1360): "Algorithm Part solves the
Partition(n, k) problem in the full-compass ASYNC model and is n-fault-tolerant in the crash-fault
model."  The model and the problem: pp. 1356-1357.  The rows are proved in `EqualGroupsPart.lean`,
the sanity facts in `EqualGroupsSanity.lean`.

## The model `model_equal_groups`

* `Algo`: deterministic programs that do not know `n`; they map the view and the pattern to a point.
  The pattern is `k` copies of the origin, so it tells the robots `k` (p. 1357, "Input: ... and an
  integer k") and nothing else.
* `World` (`world_iff`): `n ≥ 2` robots at distinct points (Non-overlap, p. 1357), `k ≥ 1`, `k ∣ n`
  (p. 1357).
* `Solves` (`solves_iff`): in every admitted event run the correct robots partition into `k` groups,
  `GoalPartitionFaulty k (n / k)`: one split and one `η > 0`, chosen for the run, such that for every
  `ε > 0` correct robots of one group are finally within `ε`, those of different groups are finally
  more than `2 η` apart, and a group has between `n / k` less the number of crashed robots and
  `n / k` correct robots (p. 1357, the reading ruled in #270).
* Axes: point robots, transparent, unlimited visibility, oblivious, anonymous, strong multiplicity
  ("a robot can tell the number of robots residing in the same point", p. 1356); compass: common
  axes, no common origin or unit (p. 1356); non-rigid moves with minimal step 1 in a variable unit;
  ASYNC as event runs (Prop. 2.7); crash faults, at most `n - 1` (`budget_eq`).  With `n` crashes no
  robot is correct and the goal says nothing, so `n - 1` is "n-fault-tolerant".  The survey does not
  record `multiplicity` and `scheduler`; they are listed in `unrecorded`.
* `team = teamAt = n`; `size` is the number of distinct start points, `n` on every world.
  `edges = degree = 0`: there is no graph.  `agents = 0` is not a cost: no program is built for a
  team, and the shapes that read the team of a run read `teamAt`.
* `colours`: scored by the memory part from the program.  It is `0` **by type** (`colours_zero`):
  oblivious robots carry no light and a view shows none.  `bits = 0` for the same reason (p. 1356).

## The time

`time u w` is the least `m` with `FormedWithin`: in every admitted run, from every time by which the
correct robots have completed `m` epochs **after the last crash** (after time `0` if nobody crashes),
the groups are formed (`FormedFrom`): one split with the sizes of the goal, correct robots of one
group within `ε`, those of different groups more than `2 η` apart, with `ε` the smaller of `η` and
half the least start distance.

* `η` is quantified inside `FormedFrom`: it exists for each run and each time `T`, it is not uniform
  over the runs.
* Why from the last crash (ARGUED, not proved): in ASYNC a robot that crashes later may stay slow
  during any number of epochs of the other robots and then move, so no uniform bound counted from
  time `0` is expected for groups of at least three robots.
* Where no `m` is enough, `timeBounded` fails and `time` is the junk value `0`: read `time` only
  together with `timeBounded` (`time_spec`).
* The source states **no** time bound for Part, and none is claimed here.  Whether Part is
  `timeBounded` is open here.  The `finite` in the time column of the rows is no result on the time:
  the generated statements read it as `True`.
* The engine's own time is not used: the goal is about the tail of the run, so `0` epochs would bound
  every solver (the engine finding of tasks 123 and 166).

## Deviations

* (D1) The adversary may choose a new origin and unit for a robot at every *Look* (engine finding
  PE-frames-per-activation).  A row proved here is therefore stronger than the source.
* (D2) `k ∤ n` (nearly balanced subsets, p. 1357) is outside the worlds: NOT FORMALISED (#391).  So
  is `n = 1`, which the engine's team `any` leaves out.
* (D3) The minimal length of a non-rigid move is not named in the source; it is 1 in the variable
  unit.

| source | Lean name | status |
|---|---|---|
| pp. 1356-1357, the model | `model_equal_groups`, `world_iff`, `solves_iff` | DEFINED; the readings PROVED |
| the survey's assumptions | `model_equal_groups_assumptions` | PROVED |
| the six hypotheses of the facts of #391, the crash budget | `goal_eq`, `faults_eq`, `events_on`, `body_eq`, `startCondition_eq`, `team_eq`, `budget_eq` | PROVED |
| p. 1357, the time `t_ε`, in epochs after the last crash | `FormedWithin`, `time_spec` | DEFINED; `time_spec` PROVED |
| a time bound | none | NOT STATED: the source gives none |
-/

namespace MobilityMatters.Survey.KGrouping.EqualGroupsModel

open MobilityMatters.Formalization
open MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Assemble.Plane.Assumptions
open MobilityMatters.Assemble.Plane.Assumptions.Family.KGrouping.Goal (groups)
open MobilityMatters.Assemble.Plane.Assumptions.Family.KGrouping.CrashGoal
open MobilityMatters.Survey.KGrouping.RandomizedSsyncModel (FormedFrom)

noncomputable section

/-- The **axes** of `k-grouping/equal-groups` (pages in the module docstring). -/
def axes_equal_groups : PlaneAxes where
  body := .point
  scheduler := .async
  memory := .oblivious
  frames := .compass
  movement := .nonRigid 1
  multiplicity := .strong
  visibility := .unlimited
  opacity := .transparent
  faults := .crash
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 1
  crashAllButOne := true
  unrecorded := ["multiplicity", "scheduler"]

/-- The **goal record** of the variant: `Partition(n, k)`, any team of at least two robots. -/
def goal_equal_groups : PlaneGoal where
  family := .kGrouping
  reading := .goal
  measure := .rounds
  team := .any

/-- The **parts** of the variant; the goal is the crash goal `meaningCrash`. -/
def parts_equal_groups : Parts where
  body := Model.Body.Point.meaning
  scheduler := Model.Scheduler.Async.meaning
  memory := Model.Memory.Oblivious.meaning
  frames := Model.Frames.Compass.meaning
  movement := Model.Movement.NonRigid.meaning 1
  multiplicity := Model.Multiplicity.Strong.meaning
  visibility := Model.Visibility.Unlimited.meaning
  opacity := Model.Opacity.Transparent.meaning
  faults := Model.Faults.Crash.meaning
  algorithm := Model.Algorithm.Deterministic.meaning
  ids := Model.Ids.Anonymous.meaning
  goal := meaningCrash goal_equal_groups

/-! ## The time -/

open Classical in
/-- The time of the last crash of an event run, `0` if no robot crashes. -/
def lastCrash {k : ℕ} {alg : PlaneAlgo axes_equal_groups k}
    {r : PlaneEventRun axes_equal_groups alg} (d : PlaneEventCrash r) : ℕ :=
  Finset.univ.sup fun i => if i ∈ d.crashed then d.crashAt i else 0

/-- **`m` epochs after the last crash suffice**: in every admitted event run the groups are formed
from every time by which the correct robots have completed `m` epochs after the last crash. -/
def FormedWithin {k : ℕ} (prog : PlaneProgram axes_equal_groups k) (w : PlaneWorld) (m : ℕ) :
    Prop :=
  ∀ h : w.1 = k, ∀ r : PlaneEventRun axes_equal_groups (prog.at w.2.pattern),
    ∀ d : PlaneEventCrash r, parts_equal_groups.eventAdmitted axes_equal_groups
      (PlaneInstance.initialConf axes_equal_groups (prog.at w.2.pattern) h w.2) r d →
    ∀ T, r.EpochsOn d.crashedᶜ m (lastCrash d) T →
      FormedFrom (groups w.2.pattern) (k / groups w.2.pattern) (correctRobots d.crashed)
        (r.posAt 0) r.posAt T

/-! ## The model -/

/-- The composed model of the parts, with the engine's time. -/
abbrev base_equal_groups : Model :=
  composeT axes_equal_groups goal_equal_groups parts_equal_groups rfl

/-- **The model of `k-grouping/equal-groups`**: the composed model of the parts, with the time
counted in epochs after the last crash (`FormedWithin`) and the colours of the program scored by
the memory part. -/
def model_equal_groups : Model :=
  { base_equal_groups with
    colours := fun u => parts_equal_groups.memory.colours u.1.c
    time := fun u w => leastBound (FormedWithin (u.1.run w.1.1) w.1)
    cost := fun u w => (leastBound (FormedWithin (u.1.run w.1.1) w.1) : ℝ)
    timeBounded := fun u w => ∃ m, FormedWithin (u.1.run w.1.1) w.1 m }

/-- The assumptions are those the survey records for the variant. -/
theorem model_equal_groups_assumptions : model_equal_groups.assumptions = Claims.k_grouping.assumptions_equal_groups := by decide

/-! ## The parts meet the hypotheses of the sanity facts of #391 -/

/-- The goal is the crash goal of #391. -/
theorem goal_eq : parts_equal_groups.goal = meaningCrash goal_equal_groups := rfl

/-- The faults are crashes. -/
theorem faults_eq : parts_equal_groups.faults = Model.Faults.Crash.meaning := rfl

/-- The runs are event runs (ASYNC). -/
theorem events_on : (parts_equal_groups.readings axes_equal_groups goal_equal_groups).events :=
  ⟨rfl, rfl⟩

/-- The robots are points. -/
theorem body_eq : parts_equal_groups.body = Model.Body.Point.meaning := rfl

/-- The axes add no start condition to that of the goal. -/
theorem startCondition_eq : parts_equal_groups.startCondition = .any := rfl

/-- Every team of at least two robots is allowed. -/
theorem team_eq : goal_equal_groups.team = .any := rfl

/-- At most `n - 1` of `n` robots crash. -/
theorem budget_eq (n : ℕ) : parts_equal_groups.faults.budget axes_equal_groups n = n - 1 := rfl

/-! ## What the fields say -/

/-- The worlds: at least two robots at distinct points, `k ≥ 1` groups, `k ∣ n`; the pattern is `k`
copies of the origin, so it tells the robots `k` and nothing else. -/
theorem world_iff (w : PlaneWorld) :
    (parts_equal_groups.readings axes_equal_groups goal_equal_groups).wellFormed w ↔
      2 ≤ w.1 ∧ Function.Injective w.2.start ∧
        w.2.pattern = Multiset.replicate (Multiset.card w.2.pattern) 0 ∧
        0 < groups w.2.pattern ∧ groups w.2.pattern ∣ w.1 :=
  ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, trivial, h.2⟩⟩

/-- On a world of `n` robots the team-free program `u` is run by `n` robots. -/
theorem run_eq (u : model_equal_groups.Algo) (w : model_equal_groups.World) :
    uniformRun axes_equal_groups goal_equal_groups
      (parts_equal_groups.readings axes_equal_groups goal_equal_groups)
      (parts_equal_groups.admitsIdle axes_equal_groups goal_equal_groups rfl) u () w.1.1 =
      ⟨w.1.1, u.1.run w.1.1, u.2 _ w.2.1⟩ := by
  classical
  unfold uniformRun
  exact dite_eq_left w.2.1

/-- Every algorithm admits every world. -/
theorem admits_all (u : model_equal_groups.Algo) (w : model_equal_groups.World) :
    model_equal_groups.admits u w := congrArg Sigma.fst (run_eq u w)

/-- **Solving, spelt out**: in every admitted event run the correct robots partition. -/
theorem solves_iff (u : model_equal_groups.Algo) (w : model_equal_groups.World) :
    model_equal_groups.Solves u w ↔
      ∀ r : PlaneEventRun axes_equal_groups ((u.1.run w.1.1).at w.1.2.pattern),
      ∀ d : PlaneEventCrash r, parts_equal_groups.eventAdmitted axes_equal_groups
        (PlaneInstance.initialConf axes_equal_groups ((u.1.run w.1.1).at w.1.2.pattern) rfl w.1.2)
          r d →
      Survey.KGrouping.GoalPartitionFaulty (groups w.1.2.pattern) (w.1.1 / groups w.1.2.pattern)
        (correctRobots d.crashed) r.posAt := by
  change (compose axes_equal_groups goal_equal_groups parts_equal_groups).Solves
    (uniformRun axes_equal_groups goal_equal_groups _ _ u () w.1.1) w ↔ _
  rw [run_eq]
  constructor
  · intro h r d ha
    have h2 := h.2
    rw [ite_eq_left events_on] at h2
    exact h2 rfl r d ha
  · intro h
    refine ⟨rfl, ?_⟩
    rw [ite_eq_left events_on]
    intro _ r d ha
    exact h r d ha

/-- Every algorithm of the model uses `0` colours, whichever way they are read: the robots are
oblivious and carry no light. -/
theorem colours_zero (u : model_equal_groups.Algo) (w : model_equal_groups.World) :
    model_equal_groups.colours u = 0 ∧ model_equal_groups.coloursAt u w = 0 := ⟨rfl, rfl⟩

/-- The time is the least sufficient number of epochs when there is one. -/
theorem time_spec (u : model_equal_groups.Algo) (w : model_equal_groups.World)
    (h : model_equal_groups.timeBounded u w) :
    FormedWithin (u.1.run w.1.1) w.1 (model_equal_groups.time u w) ∧
      ∀ m, FormedWithin (u.1.run w.1.1) w.1 m → model_equal_groups.time u w ≤ m := by
  classical
  change ∃ m, FormedWithin (u.1.run w.1.1) w.1 m at h
  change FormedWithin (u.1.run w.1.1) w.1 (leastBound _) ∧ ∀ m, _ → leastBound _ ≤ m
  unfold leastBound
  rw [dite_eq_left h]
  exact ⟨Nat.find_spec h, fun m hm => Nat.find_min' h hm⟩

end

end MobilityMatters.Survey.KGrouping.EqualGroupsModel
