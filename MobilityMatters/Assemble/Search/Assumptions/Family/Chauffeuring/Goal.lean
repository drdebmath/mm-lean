module

public import MobilityMatters.Assemble.Search.Assumptions.Goal

@[expose] public section

/-!
# The goal of the family `chauffeuring`

The active robot finds the crashed robot and carries it to an exit [Pattanayak2019Chauffeuring],
scored by the competitive ratio.  The family has no goal axis: the old engine's axes carry the
default goal `all`, read only by the weight condition (a guard, false here).
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Family.Chauffeuring.Goal

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Assumptions
open Classical

/-- The goal of the family `chauffeuring`. -/
noncomputable def meaning : Goal.Meaning where
  task := fun _ alg w => Chauffeuring alg w
  within := fun _ alg w => ∃ (i : Fin alg.k) (s t : ℝ), i.val = w.active ∧ 0 ≤ s ∧ s ≤ t ∧
      t ≤ alg.T ∧ alg.γ w alg.coins i s = w.crashed ∧
      ∃ e ∈ w.exits, alg.γ w alg.coins i t = e
  weightOk := fun w => SearchGoalKind.all = .weighted → 1 ≤ w.weight
  everyRobot := true
  startOk := Goal.commonStart
  deadline := fun _ _ alg _ => alg.T
  measure := fun _ _ alg _ => alg.T

/-- The plain reading of the weight condition. -/
theorem weightOk_iff (w : SearchInstance) : meaning.weightOk w ↔ True :=
  ⟨fun _ => trivial, fun _ h => SearchGoalKind.noConfusion h⟩

/-- The goal accepts the common start. -/
theorem acceptsCommonStart : meaning.AcceptsCommonStart := fun _ _ _ h => h

end MobilityMatters.Assemble.Search.Assumptions.Family.Chauffeuring.Goal
