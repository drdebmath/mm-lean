module

public import MobilityMatters.Survey.HybridMaintenance.Models.Tree
public import MobilityMatters.Formalization.Claims.HybridMaintenance.Tree

@[expose] public section

/-!
# The checks of the model of the variant `tree` of the family `hybrid-maintenance` against its claims

Hand-written with the model (hub task #825, 9 Dec 2026), in the layout of the generated
`Models/Assumptions/<Variant>.lean` files: the model file imports no claims, this file binds the
variant's rows to `model_tree`.

| row | source | Lean | status |
|---|---|---|---|
| `obligation_Wang2026Tree_tree_0` | [Wang2026Tree] Theorem 2, p.7 | `model_tree_row0` | STATED ONLY (DTM not formalised; the paper omits its correctness proofs, p.2) |
| lower bound, Theorem 1 p.4 | trajectory property | none | WITHHELD (not a bound on `time`) |
| optimality `time` | unknown | none | nothing to state |
| `open_tree_hybrid_maintenance_0/1/2` | open questions | none | text only (a comment in the claims file) |
-/

namespace MobilityMatters.Survey.HybridMaintenance.Models

open MobilityMatters.Formalization

/-- The **assumptions** of the model of the variant "Tree, one agent" of the family
`hybrid-maintenance` are the ones the survey records for it. -/
theorem model_tree_assumptions :
    model_tree.assumptions = Claims.hybrid_maintenance.assumptions_tree := by
  decide

/-- **Row R1 over the model** ([Wang2026Tree] Theorem 2, p.7): there is a one-robot finite
automaton that admits a world and solves Dynamic Tree Maintenance on every admitted world (any
initial tree, any start tile, any fault schedule). STATED ONLY: algorithm DTM is not formalised. -/
def model_tree_row0 : Prop :=
  Claims.hybrid_maintenance.obligation_Wang2026Tree_tree_0 model_tree model_tree_assumptions

end MobilityMatters.Survey.HybridMaintenance.Models
