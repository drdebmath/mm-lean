module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Knownchoices

@[expose] public section

/-!
# The destination of a hypercube robot is its node or a neighbour of it

Documented shared entry point for the repeated private helper `destKind` of the
`HypercubeUPath3EndOutHighCOutTAQOutRStayWFar`, `...WIn` and `...WOut` branches
(task #5011). A robot at `p` with frame `π` that answers `m` ends at `p` (answer `none`) or at the
flip of `p` along `π j` (answer `some j`).

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no survey claim) | `MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Destkind.destKind` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Destkind

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Knownchoices

/-- The node reached by a move is the start node or differs from it by one flip. -/
theorem destKind {d : ℕ} (p : Fin d → Bool) (π : Equiv.Perm (Fin d))
    (m : Option (Fin d)) : hdest p π m = p ∨ ∃ i, hdest p π m = flipR p i := by
  cases m with
  | none => exact Or.inl rfl
  | some j => exact Or.inr ⟨π j, destFlip p π j⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Destkind
