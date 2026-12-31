module

public import MobilityMatters.Assemble.Plane.Assumptions.PartsOf

@[expose] public section

/-!
# Sanity lemmas for faulty gathering goals in the plane

These lemmas check the set of correct robots, its size under a fault budget, and
the witnesses used by the run-aware gathering goals. In particular, the crash
position in indulgent rendezvous is taken from the run's `CrashData`.

**Composed engine (16 Nov 2026, task 90).** The lemmas about the plane engine are read on the
parts of the axes (`SplitCheck.partsOf`, `SplitCheck.faultsOf`, `Assemble/Plane/ComposeFacts.lean`)
instead of the legacy definitions: the budget `PlaneFaults.runBudget fl axes k` is
`(faultsOf fl).budget axes k`, and the goal `goal.holdsRun e pattern` is the goal reading
`((partsOf axes goal).readings axes goal).goalRun k alg e pattern`.  Names, arguments and
hypotheses are unchanged.  `Assemble/Plane/RestateCheck.lean` proves each statement equivalent
to its legacy form (`SplitCheck.faultsOf_budget`, `SplitCheck.goalRun_eq`).
-/

namespace MobilityMatters.Plane

open MobilityMatters.Common
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Assemble.Plane.SplitCheck (partsOf faultsOf goalOf)

/-- A robot is correct exactly when it is outside the faulty set. -/
theorem mem_correctRobots_iff {k : ℕ} (F : Set (Fin k)) (i : Fin k) :
    i ∈ correctRobots F ↔ i ∉ F := by
  simp [correctRobots]

/-- At most `f` faulty robots leaves at least `k - f` correct robots. -/
theorem correctRobots_card_lower_bound {k f : ℕ} (F : Set (Fin k))
    (hF : AtMostFaulty f F) (hk : f < k) :
    k - f ≤ (correctRobots F).card := by
  classical
  have hco : (correctRobots F : Set (Fin k)) = Fᶜ := by
    ext i
    simp [correctRobots]
  have hcard : (correctRobots F).card = k - F.ncard := by
    rw [← Set.ncard_coe_finset, hco, Set.ncard_compl F hF.1]
    simp
  rw [hcard]
  have hbound : F.ncard ≤ f := hF.2
  omega

/-- If the `k - 1` crash budget is respected, a nonempty team has a correct robot. -/
theorem correctRobots_nonempty_of_allButOne_crashes {k : ℕ}
    (F : Set (Fin k)) (hF : AtMostFaulty (k - 1) F) (hk : 0 < k) :
    (correctRobots F).Nonempty := by
  have hcard := correctRobots_card_lower_bound F hF (by omega)
  have hpos : 0 < (correctRobots F).card := by omega
  exact Finset.card_pos.mp hpos

/-- The `crashAllButOne` setting gives the budget `k - 1`. -/
theorem crashAllButOne_runBudget {axes : PlaneAxes} {k : ℕ}
    (h : axes.crashAllButOne = true) :
    (faultsOf .crash).budget axes k = k - 1 := by
  simp [faultsOf, Assumptions.Model.Faults.Crash.meaning, Assumptions.Model.Faults.crashBudget, h]

/-- A run with the all-but-one crash budget has a correct robot when the team is
nonempty. -/
theorem correctRobots_nonempty_of_crashAllButOne {axes : PlaneAxes} {k : ℕ}
    (h : axes.crashAllButOne = true) (hk : 0 < k) (F : Set (Fin k))
    (hF : AtMostFaulty ((faultsOf .crash).budget axes k) F) :
    (correctRobots F).Nonempty := by
  rw [crashAllButOne_runBudget h] at hF
  exact correctRobots_nonempty_of_allButOne_crashes F hF hk

/-- With three robots and one Byzantine fault, at least two robots are correct. -/
theorem two_correct_of_three_byzantine_budget_one (F : Set (Fin 3))
    (hF : AtMostFaulty 1 F) : 2 ≤ (correctRobots F).card := by
  have hcard := correctRobots_card_lower_bound F hF (by omega)
  omega

/-- Extract the correct-gathering statement for the *same* Byzantine witness `F`. -/
theorem correctGathering_of_holdsRun_byzantine
    {axes : PlaneAxes} {alg : PlaneAlgo axes k} {goal : PlaneGoal}
    (e : PlaneRun axes alg) (pattern : Multiset P)
    (hfaults : axes.faults = .byzantine)
    (hfamily : goal.family = .gathering)
    (hkind : goal.gatheringKind = .correct)
    (hgoal : ((partsOf axes goal).readings axes goal).goalRun k alg e pattern)
    (F : Set (Fin k))
    (hF : AtMostFaulty ((faultsOf .byzantine).budget axes k) F)
    (hsteps : ∀ t i, i ∉ F → e.FollowsStep t i) :
    Survey.Gathering.CorrectGathers (correctRobots F)
      (fun t i => (e.conf t i).1.1) := by
  have hspec := hgoal
  simp [Parts.readings, partsOf, goalOf, faultsOf, hfamily, hkind, hfaults,
    Assumptions.Family.Gathering.Goal.meaning, Assumptions.Model.Faults.Byzantine.meaning,
    Assumptions.Model.Faults.Crash.meaning] at hspec
  exact hspec F hF hsteps

/-- Extract correct gathering for the crash witness supplied by this run. -/
theorem correctGathering_of_holdsRun_crash
    {axes : PlaneAxes} {alg : PlaneAlgo axes k} {goal : PlaneGoal}
    (e : PlaneRun axes alg) (pattern : Multiset P)
    (hfaults : axes.faults = .crash)
    (hfamily : goal.family = .gathering)
    (hkind : goal.gatheringKind = .correct)
    (hgoal : ((partsOf axes goal).readings axes goal).goalRun k alg e pattern)
    (d : CrashData e)
    (hd : AtMostFaulty ((faultsOf .crash).budget axes k) d.crashed) :
    Survey.Gathering.CorrectGathers (correctRobots d.crashed)
      (fun t i => (e.conf t i).1.1) := by
  have hspec := hgoal
  simp [Parts.readings, partsOf, goalOf, faultsOf, hfamily, hkind, hfaults,
    Assumptions.Family.Gathering.Goal.meaning, Assumptions.Model.Faults.Byzantine.meaning,
    Assumptions.Model.Faults.Crash.meaning] at hspec
  exact hspec d hd

/-- Indulgent rendezvous uses the crash point recorded by the same `CrashData`
witness, with no separate choice of a faulty set or crash location. -/
theorem indulgentRendezvous_crash_location
    {axes : PlaneAxes} {alg : PlaneAlgo axes k} {goal : PlaneGoal}
    (e : PlaneRun axes alg) (pattern : Multiset P)
    (hfaults : axes.faults = .crash)
    (hfamily : goal.family = .gathering)
    (hkind : goal.gatheringKind = .reachesCrashed)
    (hgoal : ((partsOf axes goal).readings axes goal).goalRun k alg e pattern)
    (d : CrashData e)
    (hd : AtMostFaulty ((faultsOf .crash).budget axes k) d.crashed) :
    (d.crashed = ∅ → gatheringHolds (fun t i => (e.conf t i).1.1)) ∧
      (∀ i, i ∉ d.crashed → ∀ j, j ∈ d.crashed →
        Survey.Gathering.ReachesCrashed i
          ((e.conf (d.crashAt j) j).1.1)
          (fun t i => (e.conf t i).1.1)) := by
  have hspec := hgoal
  simp [Parts.readings, partsOf, goalOf, faultsOf, hfamily, hkind, hfaults,
    Assumptions.Family.Gathering.Goal.meaning, Assumptions.Model.Faults.Byzantine.meaning,
    Assumptions.Model.Faults.Crash.meaning] at hspec
  exact hspec d hd

end MobilityMatters.Plane
