module

public import MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation

@[expose] public section

/-!
# The goal `queen` of the family `evacuation`

The queen reaches an exit [Czyzowicz2018GodSaveQueen]; on the line with equal speeds the
deadline is the ratio times the distance of the exit.

The survey's assumption: `site/assumptions/a/evacuation--goal--queen.html`.  Part of the split of the geometric-search
engine by assumption (13 Nov 2026); the old engine's reading (`Task`, `TaskWithin`, `WeightOk`,
`taskDeadline`, `taskMeasure` at the family `evacuation` and this goal) is this meaning
(`Assemble/Search/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation.Goal.Queen

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Assumptions
open Classical

/-- The goal `queen` of the family `evacuation`. -/
noncomputable def meaning : Goal.Meaning where
  task := fun _ alg w => EvacuationQueen alg w
  within := fun _ alg w => ∃ (i : Fin alg.k) (t : ℝ), i.val = w.queen ∧ 0 ≤ t ∧ t ≤ alg.T ∧
      ∃ e ∈ w.exits, alg.γ w alg.coins i t = e
  weightOk := fun w => SearchGoalKind.queen = .weighted → 1 ≤ w.weight
  everyRobot := false
  startOk := Goal.commonStart
  deadline := fun D S alg w => bif D.line then (bif S.distinct then alg.T else alg.T * dist w.start w.hidden)
    else alg.T
  measure := measure

/-- The plain reading of the weight condition. -/
theorem weightOk_iff (w : SearchInstance) : meaning.weightOk w ↔ True :=
  ⟨fun _ => trivial, fun _ h => SearchGoalKind.noConfusion h⟩

/-- The goal accepts the common start. -/
theorem acceptsCommonStart : meaning.AcceptsCommonStart := fun _ _ _ h => h

end MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation.Goal.Queen
