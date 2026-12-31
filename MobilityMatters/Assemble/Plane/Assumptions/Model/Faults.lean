module

public import MobilityMatters.Assemble.Plane.Core

@[expose] public section

/-!
# The faults axis of the model `mobile-robots-in-the-plane`

The **meaning** of a fault model: the budget on a team, the constraint on a run, how a goal is read on the run (`ifNone`: the fault-free reading or the faulty one; `correctly`: a goal on the correct robots, for every fault witness of the run) and the **crash guard** read by the goal `reachesCrashed`, kept in the old form `PlaneFaults.<v> = .crash` (a proposition; plain reading `isCrash_iff`).  `correctRobots` is moved here verbatim from the engine.

The value files are `Faults/{None,Crash,Byzantine}.lean`.  Part of the split of the plane engine by assumption
(13 Nov 2026).
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Model.Faults

open MobilityMatters.AtlasAxis
open MobilityMatters.Common
open MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- The **meaning** of a value of the axis. -/
structure Meaning where
  /-- the budget on a team of `k` robots -/
  budget : PlaneAxes → ℕ → ℕ
  /-- the constraint on a run, with a budget -/
  holds : ∀ {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}, ℕ → PlaneRun axes alg → Prop
  /-- the fault-free reading of a goal, or the faulty one -/
  ifNone : Prop → Prop → Prop
  /-- a goal on the correct robots (the predicate), or the plain goal when no robot is faulty -/
  correctly : ∀ {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}, PlaneRun axes alg →
    (Finset (Fin k) → Prop) → Prop → Prop
  /-- the crash guard (old form) -/
  isCrash : Prop

/-- Correct robots are the complement of the fault witness of this run. -/
noncomputable def _root_.MobilityMatters.Assemble.Plane.correctRobots {k : ℕ} (F : Set (Fin k)) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter (fun i => i ∉ F)

/-- The **crash budget** on a team of `k` robots: `k - 1` for the wait-free variants, the variant's
budget otherwise (the old `PlaneFaults.runBudget .crash`; read by the crash value and by the goal
`reachesCrashed`). -/
def crashBudget (axes : PlaneAxes) (k : ℕ) : ℕ :=
  if axes.crashAllButOne then k - 1 else axes.faultBudget

end

end MobilityMatters.Assemble.Plane.Assumptions.Model.Faults
