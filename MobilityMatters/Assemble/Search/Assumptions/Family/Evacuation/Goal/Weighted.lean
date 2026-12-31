module

public import MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation

@[expose] public section

/-!
# The goal `weighted` of the family `evacuation`

The light robot `0` and the heavy robot `1` both reach an exit and stay there; the cost is the
weighted average of their times [Georgiou2023WeightedLine] [Georgiou2025WeightedDisk], and the known
weight of the heavy robot is at least `1`.

The survey's assumption: `site/assumptions/a/evacuation--goal--weighted.html`.  Part of the split of the geometric-search
engine by assumption (13 Nov 2026); the old engine's reading (`Task`, `TaskWithin`, `WeightOk`,
`taskDeadline`, `taskMeasure` at the family `evacuation` and this goal) is this meaning
(`Assemble/Search/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation.Goal.Weighted

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Assumptions
open Classical

/-- The goal `weighted` of the family `evacuation`. -/
noncomputable def meaning : Goal.Meaning where
  task := fun _ alg w => EvacuationWeighted alg w
  within := fun _ alg w => 1 ≤ w.weight → ∃ (a b : Fin alg.k) (t₁ t₂ : ℝ), a.val = 0 ∧ b.val = 1 ∧
        0 ≤ t₁ ∧ 0 ≤ t₂ ∧ (∃ e ∈ w.exits, ∀ s, t₁ ≤ s → alg.γ w alg.coins a s = e) ∧
        (∃ e ∈ w.exits, ∀ s, t₂ ≤ s → alg.γ w alg.coins b s = e) ∧
        weightedTime w.weight t₁ t₂ ≤ alg.T * dist w.start w.hidden
  weightOk := fun w => SearchGoalKind.weighted = .weighted → 1 ≤ w.weight
  everyRobot := false
  startOk := Goal.commonStart
  deadline := fun D S alg w => alg.T
  measure := measure

/-- The plain reading of the weight condition. -/
theorem weightOk_iff (w : SearchInstance) : meaning.weightOk w ↔ 1 ≤ w.weight :=
  ⟨fun h => h rfl, fun h _ => h⟩

/-- The goal accepts the common start. -/
theorem acceptsCommonStart : meaning.AcceptsCommonStart := fun _ _ _ h => h

end MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation.Goal.Weighted
