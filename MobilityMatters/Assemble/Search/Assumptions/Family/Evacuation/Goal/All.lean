module

public import MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation

@[expose] public section

/-!
# The goal `all` of the family `evacuation`

Every robot that the adversary has not made faulty reaches an exit
[Czyzowicz2014Evacuating]; on the line the deadline is the ratio times the distance of the exit
(divided by the slowest speed when the speeds are distinct), on the star of rays the strategy's
ratio for the number of rays `m` (known, EF1) times the distance of the exit (hub task 228,
EV-rays-deadline: formerly the absolute `alg.T`, under which no strategy met the goal on every
instance), as linear search reads rays (`Family/LinearSearch.lean` l. 23), on the boundary of a
polygon the time at the start.

The survey's assumption: `site/assumptions/a/evacuation--goal--all.html`.  Part of the split of the geometric-search
engine by assumption (13 Nov 2026); the old engine's reading (`Task`, `TaskWithin`, `WeightOk`,
`taskDeadline`, `taskMeasure` at the family `evacuation` and this goal) is this meaning
(`Assemble/Search/SplitCheck.lean`, by `rfl`).
-/

namespace MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation.Goal.All

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Assumptions
open Classical

/-- The goal `all` of the family `evacuation`. -/
noncomputable def meaning : Goal.Meaning where
  task := fun _ alg w => EvacuationAll alg w
  within := fun _ alg w => ∀ i, i.val ∉ w.faulty → ∃ t, 0 ≤ t ∧ t ≤ alg.T ∧
      ∃ e ∈ w.exits, alg.γ w alg.coins i t = e
  weightOk := fun w => SearchGoalKind.all = .weighted → 1 ≤ w.weight
  everyRobot := true
  startOk := Goal.commonStart
  deadline := fun D S alg w => bif D.line then (bif S.distinct then
      alg.speedBound w.speeds * dist w.start w.hidden / min (w.speeds 0) (w.speeds 1)
      else alg.T * dist w.start w.hidden)
    else bif D.rays then alg.raysBound w.rays * dist w.start w.hidden
    else bif D.boundaryStart then
      (bif D.shapeStart then alg.shapeBound w.domain w.start else alg.startBound w.start)
    else alg.T
  measure := measure

/-- The plain reading of the weight condition. -/
theorem weightOk_iff (w : SearchInstance) : meaning.weightOk w ↔ True :=
  ⟨fun _ => trivial, fun _ h => SearchGoalKind.noConfusion h⟩

/-- The goal accepts the common start. -/
theorem acceptsCommonStart : meaning.AcceptsCommonStart := fun _ _ _ h => h

end MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation.Goal.All
