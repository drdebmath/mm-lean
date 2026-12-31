module

public import MobilityMatters.Assemble.Plane.Assumptions.Family.Goal
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Survey.CircleFormation.Goal

@[expose] public section

/-!
# Circle formation: the goal leaf of the plane engine (hub task 352)

The goal of the family `circle-formation` as a `Family.Goal.Meaning` of the plane engine.
The reading is chosen by one flag `onCircle`:

* `false` -- the variant `basic`: the frozen goal `Survey.CircleFormation.Goal`
  ([Flocchini2017Uniform] p. 6, robots frozen on the circle from some time on);
* `true` -- the variant `ssync`: `Survey.CircleFormation.GoalOnCircle`, from some round on the
  robots are at distinct points of one fixed circle and may move on it
  ([Defago2008NonUniform] Problem 3.2 p. 8, Thm 5.15 p. 20; [Defago2002Circle] p. 97).

The start condition is the survey's precondition: the robots start at distinct points.
The family has no faults; the faulty and the fault-free readings coincide (`F.ifNone`).

| source | Lean | status |
|---|---|---|
| goal of `basic` read on a run / event run | `holdsRun_basic_iff`, `holdsEv_basic_iff` (= `GoalBasic`) | PROVED (definitional bridge) |
| goal of `ssync` read on a run / event run | `holdsRun_ssync_iff`, `holdsEv_ssync_iff` (= `GoalSsync`) | PROVED (definitional bridge) |
| goal from round `T` | `holdsRunFrom_*_iff`, `holdsEvFrom_*_iff` (`FinishedAt` / `OnCircleFrom`) | PROVED |
| the goal is reached in some round | `circleGoal_iff_exists_from` | PROVED |
| frozen goal implies the `ssync` goal | `circleGoal_of_goal`, `holdsEv_ssync_of_basic` | PROVED |
| start = distinct points | `start_iff` | PROVED |
| `meaning (goal : PlaneGoal)` | -- | NOT STATED: needs the `PlaneFamily.circleFormation` constructor and the `PlaneGoal.circleOnCircle` field of `Assemble/Plane/Core.lean` (coordinator step 2b of hub task 352); it will be `meaningOf goal.circleOnCircle` |
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Family.CircleFormation.Goal

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

def circleGoal (onCircle : Bool) {k : ℕ} (pos : ℕ → Config k) : Prop :=
  cond onCircle (Survey.CircleFormation.GoalOnCircle pos) (Survey.CircleFormation.Goal pos)

def circleGoalFrom (onCircle : Bool) {k : ℕ} (pos : ℕ → Config k) (T : ℕ) : Prop :=
  cond onCircle (Survey.CircleFormation.OnCircleFrom pos T) (Survey.CircleFormation.FinishedAt pos T)

theorem circleGoal_iff_exists_from (b : Bool) {k : ℕ} (pos : ℕ → Config k) :
    circleGoal b pos ↔ ∃ T, circleGoalFrom b pos T := by
  cases b
  · exact Survey.CircleFormation.goal_iff_finishedAt
  · exact Survey.CircleFormation.goalOnCircle_iff_onCircleFrom

theorem circleGoal_of_goal (b : Bool) {k : ℕ} {pos : ℕ → Config k}
    (h : Survey.CircleFormation.Goal pos) : circleGoal b pos := by
  cases b
  · exact h
  · exact Survey.CircleFormation.goal_imp_goalOnCircle h

theorem circleGoal_imp_goalOnCircle (b : Bool) {k : ℕ} {pos : ℕ → Config k}
    (h : circleGoal b pos) : Survey.CircleFormation.GoalOnCircle pos := by
  cases b
  · exact Survey.CircleFormation.goal_imp_goalOnCircle h
  · exact h

def meaningOf (onCircle : Bool) : Family.Goal.Meaning where
  start _ _ w := Function.Injective w.2.start
  holdsRun F {_} {k} {_} e _ :=
    let pos : ℕ → Config k := fun t i => (e.conf t i).1.1
    F.ifNone (circleGoal onCircle pos) (circleGoal onCircle pos)
  holdsRunFrom F {_} {k} {_} e _ T :=
    let pos : ℕ → Config k := fun t i => (e.conf t i).1.1
    F.ifNone (circleGoalFrom onCircle pos T) (circleGoalFrom onCircle pos T)
  holdsEv F {_} pos _ _ _ := F.ifNone (circleGoal onCircle pos) (circleGoal onCircle pos)
  holdsEvFrom F {_} pos _ _ _ T :=
    F.ifNone (circleGoalFrom onCircle pos T) (circleGoalFrom onCircle pos T)

theorem start_iff (b : Bool) (axes : PlaneAxes) (V : Model.Visibility.Meaning) (w : PlaneWorld) :
    (meaningOf b).start axes V w ↔ Function.Injective w.2.start := Iff.rfl

theorem holdsRun_basic_iff {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (e : PlaneRun axes alg) (pat : Multiset P) :
    (meaningOf false).holdsRun Model.Faults.None.meaning e pat ↔
      Survey.CircleFormation.GoalBasic (fun t i => (e.conf t i).1.1) := Iff.rfl

theorem holdsRun_ssync_iff {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (e : PlaneRun axes alg) (pat : Multiset P) :
    (meaningOf true).holdsRun Model.Faults.None.meaning e pat ↔
      Survey.CircleFormation.GoalSsync (fun t i => (e.conf t i).1.1) := Iff.rfl

theorem holdsRunFrom_basic_iff {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (e : PlaneRun axes alg) (pat : Multiset P) (T : ℕ) :
    (meaningOf false).holdsRunFrom Model.Faults.None.meaning e pat T ↔
      Survey.CircleFormation.FinishedAt (fun t i => (e.conf t i).1.1) T := Iff.rfl

theorem holdsRunFrom_ssync_iff {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (e : PlaneRun axes alg) (pat : Multiset P) (T : ℕ) :
    (meaningOf true).holdsRunFrom Model.Faults.None.meaning e pat T ↔
      Survey.CircleFormation.OnCircleFrom (fun t i => (e.conf t i).1.1) T := Iff.rfl

theorem holdsEv_basic_iff {k : ℕ} (pos : ℕ → Config k) (cr : Set (Fin k)) (tm : Fin k → ℕ)
    (pat : Multiset P) :
    (meaningOf false).holdsEv Model.Faults.None.meaning pos cr tm pat ↔
      Survey.CircleFormation.GoalBasic pos := Iff.rfl

theorem holdsEv_ssync_iff {k : ℕ} (pos : ℕ → Config k) (cr : Set (Fin k)) (tm : Fin k → ℕ)
    (pat : Multiset P) :
    (meaningOf true).holdsEv Model.Faults.None.meaning pos cr tm pat ↔
      Survey.CircleFormation.GoalSsync pos := Iff.rfl

theorem holdsEvFrom_basic_iff {k : ℕ} (pos : ℕ → Config k) (cr : Set (Fin k))
    (tm : Fin k → ℕ) (pat : Multiset P) (T : ℕ) :
    (meaningOf false).holdsEvFrom Model.Faults.None.meaning pos cr tm pat T ↔
      Survey.CircleFormation.FinishedAt pos T := Iff.rfl

theorem holdsEvFrom_ssync_iff {k : ℕ} (pos : ℕ → Config k) (cr : Set (Fin k))
    (tm : Fin k → ℕ) (pat : Multiset P) (T : ℕ) :
    (meaningOf true).holdsEvFrom Model.Faults.None.meaning pos cr tm pat T ↔
      Survey.CircleFormation.OnCircleFrom pos T := Iff.rfl

theorem holdsEv_ssync_of_basic {k : ℕ} (pos : ℕ → Config k) (cr : Set (Fin k))
    (tm : Fin k → ℕ) (pat : Multiset P)
    (h : (meaningOf false).holdsEv Model.Faults.None.meaning pos cr tm pat) :
    (meaningOf true).holdsEv Model.Faults.None.meaning pos cr tm pat :=
  Survey.CircleFormation.goalSsync_of_goal h


/-- **The goal of a circle-formation goal record** (hub task 352, coordinator 2b of 11 Dec 2026):
the frozen goal, or the goal on one fixed circle when `goal.circleOnCircle`. -/
def meaning (goal : PlaneGoal) : Family.Goal.Meaning := meaningOf goal.circleOnCircle

theorem meaning_eq (goal : PlaneGoal) : meaning goal = meaningOf goal.circleOnCircle := rfl

end

end MobilityMatters.Assemble.Plane.Assumptions.Family.CircleFormation.Goal
