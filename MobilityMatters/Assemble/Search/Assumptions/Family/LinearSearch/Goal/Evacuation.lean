module

public import MobilityMatters.Assemble.Search.Assumptions.Family.LinearSearch

@[expose] public section

/-!
# The goal `evacuation` of the family `linear-search`

Every robot that is not faulty reaches the target, within the ratio times its distance (divided
by the slowest speed when the speeds are distinct [Bampas2019Speeds]).

The survey's assumption: `site/assumptions/a/linear-search--goal--evacuation.html`.  Part of the split of the geometric-search
engine by assumption (13 Nov 2026); the old engine's reading at the family `linear-search` and this
goal is this meaning (`Assemble/Search/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Family.LinearSearch.Goal.Evacuation

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Assumptions
open Classical

/-- The goal `evacuation` of the family `linear-search`. -/
noncomputable def meaning : Goal.Meaning where
  task := fun ρ alg w => ρ.read (LinearEvacuation alg w) (LinearEvacuationRandom alg w)
  within := fun ρ alg w => ρ.read (∀ i, i.val ∉ w.faulty → ∃ t, 0 ≤ t ∧ t ≤ alg.T * dist w.start w.hidden ∧
          alg.γ w alg.coins i t = w.hidden) (LinearSearchRandomWithin alg w)
  weightOk := fun w => SearchGoalKind.evacuation = .weighted → 1 ≤ w.weight
  everyRobot := false
  startOk := Goal.commonStart
  deadline := fun D S alg w => bif D.line then (bif S.distinct then
      alg.speedBound w.speeds / min (w.speeds 0) (w.speeds 1) else alg.T)
    else bif D.rays then alg.raysBound w.rays else alg.T
  measure := measure

/-- The plain reading of the weight condition. -/
theorem weightOk_iff (w : SearchInstance) : meaning.weightOk w ↔ True :=
  ⟨fun _ => trivial, fun _ h => SearchGoalKind.noConfusion h⟩

/-- The goal accepts the common start. -/
theorem acceptsCommonStart : meaning.AcceptsCommonStart := fun _ _ _ h => h

end MobilityMatters.Assemble.Search.Assumptions.Family.LinearSearch.Goal.Evacuation
