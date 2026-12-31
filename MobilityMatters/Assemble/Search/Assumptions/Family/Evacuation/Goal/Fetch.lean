module

public import MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation

@[expose] public section

/-!
# The goal `fetch` of the family `evacuation`

A robot that is not faulty reaches the treasure and then an exit [Georgiou2019SearchFetch].

The survey's assumption: `site/assumptions/a/evacuation--goal--fetch.html`.  Part of the split of the geometric-search
engine by assumption (13 Nov 2026); the old engine's reading (`Task`, `TaskWithin`, `WeightOk`,
`taskDeadline`, `taskMeasure` at the family `evacuation` and this goal) is this meaning
(`Assemble/Search/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation.Goal.Fetch

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Assumptions
open Classical

/-- The goal `fetch` of the family `evacuation`. -/
noncomputable def meaning : Goal.Meaning where
  task := fun _ alg w => EvacuationFetch alg w
  within := fun _ alg w => ∃ i t₁ t₂, i.val ∉ w.faulty ∧ 0 ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ alg.T ∧
      alg.γ w alg.coins i t₁ = w.hidden ∧ ∃ e ∈ w.exits, alg.γ w alg.coins i t₂ = e
  weightOk := fun w => SearchGoalKind.fetch = .weighted → 1 ≤ w.weight
  everyRobot := false
  startOk := Goal.commonStart
  deadline := fun D S alg w => alg.T
  measure := measure

/-- The plain reading of the weight condition. -/
theorem weightOk_iff (w : SearchInstance) : meaning.weightOk w ↔ True :=
  ⟨fun _ => trivial, fun _ h => SearchGoalKind.noConfusion h⟩

/-- The goal accepts the common start. -/
theorem acceptsCommonStart : meaning.AcceptsCommonStart := fun _ _ _ h => h

end MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation.Goal.Fetch
