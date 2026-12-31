module

public import MobilityMatters.Assemble.Search.Assumptions.Family.LinearSearch

@[expose] public section

/-!
# The goal `search` of the family `linear-search`

A robot that is not faulty reaches the target [BaezaYates1993Searching], within the ratio times
its distance; for a randomised strategy, in every outcome and in expectation [Kao1996Randomized].

The survey's assumption: `site/assumptions/a/linear-search--goal--search.html`.  Part of the split of the geometric-search
engine by assumption (13 Nov 2026); the old engine's reading at the family `linear-search` and this
goal is this meaning (`Assemble/Search/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Family.LinearSearch.Goal.Search

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Assumptions
open Classical

/-- The goal `search` of the family `linear-search`. -/
noncomputable def meaning : Goal.Meaning where
  task := fun ρ alg w => ρ.read (LinearSearch alg w) (LinearSearchRandom alg w)
  within := fun ρ alg w => ρ.read (∃ i t, i.val ∉ w.faulty ∧ 0 ≤ t ∧ t ≤ alg.T * dist w.start w.hidden ∧
          alg.γ w alg.coins i t = w.hidden) (LinearSearchRandomWithin alg w)
  weightOk := fun w => SearchGoalKind.search = .weighted → 1 ≤ w.weight
  everyRobot := false
  startOk := Goal.commonStart
  deadline := fun D S alg w => bif D.rays then alg.raysBound w.rays else alg.T
  measure := measure

/-- The plain reading of the weight condition. -/
theorem weightOk_iff (w : SearchInstance) : meaning.weightOk w ↔ True :=
  ⟨fun _ => trivial, fun _ h => SearchGoalKind.noConfusion h⟩

/-- The goal accepts the common start. -/
theorem acceptsCommonStart : meaning.AcceptsCommonStart := fun _ _ _ h => h

end MobilityMatters.Assemble.Search.Assumptions.Family.LinearSearch.Goal.Search
