module

public import MobilityMatters.Formalization.Bound.Dispersion.Rooted
public import MobilityMatters.Formalization.Bound.Dispersion.Ring
public import MobilityMatters.Formalization.Bound.Dispersion.TreeRooted
public import MobilityMatters.Survey.Dispersion.CountedMemoryTree

@[expose] public section

/-!
# Three `Ω(log k)` rows of [Augustine2018Tradeoffs] at their bound statements (hub task 972)

Repair 3 of the formalisation audit (Lean `edd89f4e`) credits a row only through its bound
statement `Claims.dispersion.<row>_at_model`. The rows

* `obligation_lb_Augustine2018Tradeoffs_rooted_1` (over `model_rooted`),
* `obligation_lb_Augustine2018Tradeoffs_ring_1` (over `model_ring`),
* `obligation_lb_Augustine2018Tradeoffs_tree_rooted_1` (over `model_tree_rooted`)

were proved exactly as generated, at the generated model with its assumptions theorem, but stated
as a conjunction with a non-vacuity witness (`CountedMemoryLower.*_nonvacuous`,
`CountedMemoryTree.*_nonvacuous`). The first conjunct is definitionally the bound statement (the
rows have no scope parameters and no witnesses in `Formalization/Bindings.json`), so each theorem
here is its projection. The argument is the identifier charge (`labelCharge` of
`composeTCounted`), not the source's counting argument; see the tracker.
-/

namespace MobilityMatters.Survey.Dispersion.Rows.AugustineAtModel

/-- Row `lb_Augustine2018Tradeoffs_rooted_1` at its bound statement (own model `model_rooted`). -/
theorem obligation_lb_Augustine2018Tradeoffs_rooted_1_at_model :
    Claims.dispersion.obligation_lb_Augustine2018Tradeoffs_rooted_1_at_model :=
  CountedMemoryLower.obligation_lb_Augustine2018Tradeoffs_rooted_1_nonvacuous.1

/-- Row `lb_Augustine2018Tradeoffs_ring_1` at its bound statement (own model `model_ring`). -/
theorem obligation_lb_Augustine2018Tradeoffs_ring_1_at_model :
    Claims.dispersion.obligation_lb_Augustine2018Tradeoffs_ring_1_at_model :=
  CountedMemoryLower.obligation_lb_Augustine2018Tradeoffs_ring_1_nonvacuous.1

/-- Row `lb_Augustine2018Tradeoffs_tree_rooted_1` at its bound statement (own model
`model_tree_rooted`). -/
theorem obligation_lb_Augustine2018Tradeoffs_tree_rooted_1_at_model :
    Claims.dispersion.obligation_lb_Augustine2018Tradeoffs_tree_rooted_1_at_model :=
  CountedMemoryTree.obligation_lb_Augustine2018Tradeoffs_tree_rooted_1_nonvacuous.1

end MobilityMatters.Survey.Dispersion.Rows.AugustineAtModel
