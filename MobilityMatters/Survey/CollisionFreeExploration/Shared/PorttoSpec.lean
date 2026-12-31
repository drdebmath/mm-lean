module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.Shared.Helpers13

@[expose] public section

/-!
# The port found by `portTo` on a view

One copy of `portTo_spec` for the radius-2 algorithm `r2Algo`, shared by `TwoRadius2CycleACommon`,
`TwoRadius2DepartCycleA` and `TwoRadius2DepartCycleB` (variant `two_radius_2`). Each keeps its old
`portTo_spec` as a thin application of `PorttoSpec.portTo_spec`.

| Source | Lean name | Status |
|---|---|---|
| `r2Algo` (`TwoRadius2Algo`): port search `portTo` on a view | `PorttoSpec.portTo_spec` | PROVED (helper) |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.PorttoSpec

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Run

/-- If `portTo vw ws` returns `p`, then `p` is a port of the view `vw` and the one-step walk `[p]` is the same as `ws` on the view. -/
theorem portTo_spec (vw : View) (ws : List ℕ) (p : ℕ) (h : portTo vw ws = some p) :
    p < vw.deg ∧ vw.same [p] ws = true := by
  unfold portTo at h
  have h1 := List.find?_some h
  exact ⟨List.mem_range.1 (List.mem_of_find?_eq_some h), h1⟩

end MobilityMatters.Survey.CollisionFreeExploration.PorttoSpec
