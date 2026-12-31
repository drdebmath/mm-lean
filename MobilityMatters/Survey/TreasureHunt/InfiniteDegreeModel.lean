module

public import MobilityMatters.Assemble.GraphAgents.InfiniteDegree
public import MobilityMatters.Formalization.Claims.TreasureHunt.InfiniteDegrees

@[expose] public section

/-!
# The model of `treasure-hunt/infinite-degrees` on graphs with nodes of infinite degree (hub task #106)

NOT GENERATED (scope ruling of 8 Dec 2026, Q3).  The treasure-hunt model of
`Assemble/GraphAgents/InfiniteDegree.lean` (`modelTH`) under the variant's assumptions, with the
quantity `q = w(b, t)` (the weight of the start and the treasure) of [Pattanayak2024Treasure]
Theorem 2.1 (p.6) and Proposition 2.1 (p.7), as a `Model.WithNat`.  The existing
`model_infinite_degrees` is unchanged.

| source | Lean | status |
|---|---|---|
| Thm 2.1 (p.6) `O(w(b,t))`, Prop 2.1 (p.7) `Ω(w(b,t))`: `q = w(b, t)` | `model_infinite_degrees_treasureWeight` (`_toModel`, `_assumptions`, `_q`: `rfl`) | DEFINED |
-/

namespace MobilityMatters.Survey.TreasureHunt.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents.InfiniteDegree

/-- The treasure-hunt model with infinite degrees and `q = w(b, t)`. -/
noncomputable def model_infinite_degrees_treasureWeight : Model.WithNat "treasureWeight" :=
  { modelTH Claims.treasure_hunt.assumptions_infinite_degrees with
    q := fun w : THInstance => w.weightST }

/-- Forgetting the parameter `q`, `model_infinite_degrees_treasureWeight` is the unchanged treasure-hunt model `modelTH` under `Claims.treasure_hunt.assumptions_infinite_degrees`; closed by `rfl`. -/
theorem model_infinite_degrees_treasureWeight_toModel :
    model_infinite_degrees_treasureWeight.toModel =
      modelTH Claims.treasure_hunt.assumptions_infinite_degrees := rfl

/-- The assumptions of `model_infinite_degrees_treasureWeight` are exactly `Claims.treasure_hunt.assumptions_infinite_degrees`; closed by `rfl`. -/
theorem model_infinite_degrees_treasureWeight_assumptions :
    model_infinite_degrees_treasureWeight.assumptions =
      Claims.treasure_hunt.assumptions_infinite_degrees := rfl

/-- For every treasure-hunt instance `w`, the quantity `q` of `model_infinite_degrees_treasureWeight` is the weight `w.weightST` of the start and the treasure; closed by `rfl`. -/
theorem model_infinite_degrees_treasureWeight_q (w : THInstance) :
    model_infinite_degrees_treasureWeight.q w = w.weightST := rfl

end MobilityMatters.Survey.TreasureHunt.Models
