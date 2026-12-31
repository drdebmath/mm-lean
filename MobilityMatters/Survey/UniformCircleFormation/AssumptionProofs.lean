module

public import MobilityMatters.Survey.UniformCircleFormation.ExecutionFacts
public import MobilityMatters.Survey.PatternFormation.ExecutionAssumptions
public import MobilityMatters.Assemble.Plane.Assumptions.Family.UniformCircleFormation.Goal

@[expose] public section

/-! # UniformCircleFormation's co-located adversary over the assumption meanings.

The ASYNC, fault-free uniform-circle obstruction is proved directly using the actual
execution and the goal meaning. The old assembler and its model equalities are absent.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AssumptionProofs

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane MobilityMatters.Specs

/-- Every uniform starting configuration has an allowed home execution that fails to form a regular polygon,
for the ASYNC and no-fault meanings, any frame group, and the uniform-circle goal. -/
theorem uniform_start_unsolvable (X : Compose.Parts) (axes : PlaneAxes) (goal : PlaneGoal)
    (hs : X.scheduler = Assumptions.Model.Scheduler.Async.meaning)
    (hf : X.faults = Assumptions.Model.Faults.None.meaning)
    (hg : X.goal = Assumptions.Family.UniformCircleFormation.Goal.meaning goal)
    (ho : axes.opacity = .transparent)
    {k : ℕ} (hk : 2 ≤ k) (alg : PlaneAlgo axes k)
    (c0 : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory))
    (h0 : ∀ i j, c0 i = c0 j) (pattern : Multiset P) :
    ∃ e : PlaneRun axes alg,
      e.conf 0 = c0 ∧
      (X.readings axes goal).sched k alg e ∧
      (X.readings axes goal).frames k alg e ∧
      (X.readings axes goal).faults k alg e ∧
      ¬ (X.readings axes goal).goalRun k alg e pattern := by
  let e := (Survey.PatternFormation.Scope.homeExec axes alg c0).toRun
  obtain ⟨hsch, hfr, hfl⟩ := Survey.PatternFormation.Scope.homeExec_admitted_parts
    X axes goal hs hf alg (by omega) c0
  refine ⟨e, rfl, hsch, hfr, hfl, ?_⟩
  change ¬ X.goal.holdsRun X.faults e pattern
  rw [hg, hf]
  exact Proofs.home_never_forms axes ho hk alg c0 h0

end MobilityMatters.Survey.UniformCircleFormation.AssumptionProofs
