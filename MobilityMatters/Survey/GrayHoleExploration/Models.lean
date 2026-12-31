module

public import MobilityMatters.Assemble.GrayHole
public import MobilityMatters.Formalization.Claims.GrayHoleExploration.RingWhiteboards
public import MobilityMatters.Formalization.Claims.GrayHoleExploration.RingWhiteboardsScattered
public import MobilityMatters.Formalization.Claims.GrayHoleExploration.RingWhiteboardsUnknown
public import MobilityMatters.Formalization.Claims.GrayHoleExploration.RingPebbles
public import MobilityMatters.Formalization.Claims.GrayHoleExploration.RingPebblesScattered
public import MobilityMatters.Formalization.Claims.GrayHoleExploration.RingF2f
public import MobilityMatters.Formalization.Claims.GrayHoleExploration.RingF2fUnknown
public import MobilityMatters.Formalization.Claims.GrayHoleExploration.TreeAny
public import MobilityMatters.Formalization.Claims.GrayHoleExploration.TreeHome
public import MobilityMatters.Formalization.Claims.GrayHoleExploration.GraphHome
public import MobilityMatters.Formalization.Claims.GrayHoleExploration.GraphBlackHole

@[expose] public section

/-!
# The models of `gray-hole-exploration` without Byzantine agents

The eleven variants of the family whose agents are all honest, assembled by the engine
`Assemble/GrayHole.lean` (hub task 3290; source contract: hub task 2491).  `scripts/formalize.py`
binds the rows to these models (`HAND_WRITTEN_BINDINGS`, `Formalization/Bound/GrayHoleExploration/`).

| Source | Lean name | Status |
|---|---|---|
| the models ([Goswami2025Perpetual] Sect. 2; [Bhattacharya2025Perpetual] Sect. 2; [Bhattacharya2026GrayHole] Sect. 1.1) | `model_<variant>` | DEFINED |
| the survey's assumptions of the variant | `model_<variant>_assumptions` | PROVED |

## Conventions

* The gray hole, the start and the port labels belong to the instance; the adversary's activation
  schedule is quantified in `Solves`.  A lower bound is therefore stated over a class of instances.
* With a known size an algorithm admits only instances of that size, so a claim is read for every size.
* Rings are oriented and agents have distinct identifiers.
* `ring_pebbles` has two pebbles at the home; `ring_pebbles_scattered` has one pebble per agent.
* A board is append-only and unbounded; its size is not measured.  [Goswami2025Perpetual] uses a board
  of constant size.
* `bits` is `0` for a protocol without a state bound, so a memory row asks for `1 ≤ bits`.
* The four variants with Byzantine agents have no model here: their bounds depend on the number of
  Byzantine agents.
-/

namespace MobilityMatters.Survey.GrayHoleExploration.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GrayHole

/-- The model of the variant `ring_whiteboards`. -/
noncomputable def model_ring_whiteboards : Model := assemble axes_ring_whiteboards ghGoal

theorem model_ring_whiteboards_assumptions :
    model_ring_whiteboards.assumptions = Claims.gray_hole_exploration.assumptions_ring_whiteboards := rfl

/-- The model of the variant `ring_whiteboards_scattered`. -/
noncomputable def model_ring_whiteboards_scattered : Model := assemble axes_ring_whiteboards_scattered ghGoal

theorem model_ring_whiteboards_scattered_assumptions :
    model_ring_whiteboards_scattered.assumptions = Claims.gray_hole_exploration.assumptions_ring_whiteboards_scattered := rfl

/-- The model of the variant `ring_whiteboards_unknown`. -/
noncomputable def model_ring_whiteboards_unknown : Model := assemble axes_ring_whiteboards_unknown ghGoal

theorem model_ring_whiteboards_unknown_assumptions :
    model_ring_whiteboards_unknown.assumptions = Claims.gray_hole_exploration.assumptions_ring_whiteboards_unknown := rfl

/-- The model of the variant `ring_pebbles`. -/
noncomputable def model_ring_pebbles : Model := assemble axes_ring_pebbles ghGoal

theorem model_ring_pebbles_assumptions :
    model_ring_pebbles.assumptions = Claims.gray_hole_exploration.assumptions_ring_pebbles := rfl

/-- The model of the variant `ring_pebbles_scattered`. -/
noncomputable def model_ring_pebbles_scattered : Model := assemble axes_ring_pebbles_scattered ghGoal

theorem model_ring_pebbles_scattered_assumptions :
    model_ring_pebbles_scattered.assumptions = Claims.gray_hole_exploration.assumptions_ring_pebbles_scattered := rfl

/-- The model of the variant `ring_f2f`. -/
noncomputable def model_ring_f2f : Model := assemble axes_ring_f2f ghGoal

theorem model_ring_f2f_assumptions :
    model_ring_f2f.assumptions = Claims.gray_hole_exploration.assumptions_ring_f2f := rfl

/-- The model of the variant `ring_f2f_unknown`. -/
noncomputable def model_ring_f2f_unknown : Model := assemble axes_ring_f2f_unknown ghGoal

theorem model_ring_f2f_unknown_assumptions :
    model_ring_f2f_unknown.assumptions = Claims.gray_hole_exploration.assumptions_ring_f2f_unknown := rfl

/-- The model of the variant `tree_any`. -/
noncomputable def model_tree_any : Model := assemble axes_tree_any ghGoal

theorem model_tree_any_assumptions :
    model_tree_any.assumptions = Claims.gray_hole_exploration.assumptions_tree_any := rfl

/-- The model of the variant `tree_home`. -/
noncomputable def model_tree_home : Model := assemble axes_tree_home ghGoal

theorem model_tree_home_assumptions :
    model_tree_home.assumptions = Claims.gray_hole_exploration.assumptions_tree_home := rfl

/-- The model of the variant `graph_home`. -/
noncomputable def model_graph_home : Model := assemble axes_graph_home ghGoal

theorem model_graph_home_assumptions :
    model_graph_home.assumptions = Claims.gray_hole_exploration.assumptions_graph_home := rfl

/-- The model of the variant `graph_black_hole`. -/
noncomputable def model_graph_black_hole : Model := assemble axes_graph_black_hole ghGoal

theorem model_graph_black_hole_assumptions :
    model_graph_black_hole.assumptions = Claims.gray_hole_exploration.assumptions_graph_black_hole := rfl

end MobilityMatters.Survey.GrayHoleExploration.Models
