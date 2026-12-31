module

public import MobilityMatters.Assemble.Search.Assumptions.Goal

@[expose] public section

/-!
# The goal of the family `patrolling`

The robots patrol the fence, scored by the idle time, a function of the length of the fence, the
team and the speeds [Czyzowicz2011Patrolling]; every robot starts at a point **of the fence** the
algorithm chooses ([Czyzowicz2011Patrolling, Definitions 1 and 2]; the old engine's
`assemblePatrol`).  The family has no goal axis: the old engine's axes carry the default goal
`all`, read only by the weight condition (a guard, false here).
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Family.Patrolling.Goal

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Assumptions
open Classical

/-- The goal of the family `patrolling`. -/
noncomputable def meaning : Goal.Meaning where
  task := fun _ alg w => Patrolling alg w
  within := fun _ alg w => Idle (alg.γ w alg.coins) w.fence alg.T
  weightOk := fun w => SearchGoalKind.all = .weighted → 1 ≤ w.weight
  everyRobot := true
  startOk := fun alg w => ∀ (r : Fin alg.k → ℝ) (i : Fin alg.k), alg.γ w r i 0 ∈ w.fence
  deadline := fun _ _ alg w => alg.fenceBound w.len w.k w.speeds
  measure := fun _ _ alg w => alg.fenceBound w.len w.k w.speeds

/-- The plain reading of the weight condition. -/
theorem weightOk_iff (w : SearchInstance) : meaning.weightOk w ↔ True :=
  ⟨fun _ => trivial, fun _ h => SearchGoalKind.noConfusion h⟩

/-- The goal accepts the common start on the fence. -/
theorem acceptsCommonStart : meaning.AcceptsCommonStart := fun _ w hs h r i => by
  rw [h r i]
  exact hs

end MobilityMatters.Assemble.Search.Assumptions.Family.Patrolling.Goal
