module

public import MobilityMatters.Assemble.GraphAgents.InfiniteDegree
public import MobilityMatters.Formalization.Claims.Rendezvous.InfiniteDegrees

@[expose] public section

/-!
# Models of `rendezvous/infinite-degrees` on graphs with nodes of infinite degree (hub task #106)

NOT GENERATED (scope ruling of 8 Dec 2026, Q3).  The rendezvous model of
`Assemble/GraphAgents/InfiniteDegree.lean` (`modelRV`, nodes of countably infinite degree, time from
the earlier wakeup) under the variant's assumptions, with the quantity of each row of
[Pattanayak2024Treasure] as a `Model.WithNat` (`Formalization/Framework/NatQuantity.lean`).  The
existing finite-instance `model_infinite_degrees` is unchanged and stays a named sibling.

| source | Lean | status |
|---|---|---|
| Thm 3.1 (p.9), `O((W log L)^3)`: `q = W * log₂ L` | `model_infinite_degrees_weightLogL` (`_toModel`, `_assumptions`, `_q`: `rfl`) | DEFINED |
| Prop 3.1 (p.9), `Ω(max(W, log L))`: `q = max W (log₂ L)` | `model_infinite_degrees_maxWLogL` (`_toModel`, `_assumptions`, `_q`: `rfl`) | DEFINED |
-/

namespace MobilityMatters.Survey.Rendezvous.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents.InfiniteDegree

/-- The rendezvous model with infinite degrees and `q = W * log₂ L` (Theorem 3.1). -/
noncomputable def model_infinite_degrees_weightLogL : Model.WithNat "rvWeightTimesLogL" :=
  { modelRV Claims.rendezvous.assumptions_infinite_degrees with
    q := fun w : RVInstance => w.W * Nat.log 2 w.L }

/-- The underlying `Model` of `model_infinite_degrees_weightLogL` is the infinite-degree rendezvous model `modelRV` under the variant assumptions; only the quantity `q` was added. Holds by `rfl`. -/
theorem model_infinite_degrees_weightLogL_toModel :
    model_infinite_degrees_weightLogL.toModel =
      modelRV Claims.rendezvous.assumptions_infinite_degrees := rfl

/-- The assumptions of `model_infinite_degrees_weightLogL` are exactly `Claims.rendezvous.assumptions_infinite_degrees`. Holds by `rfl`. -/
theorem model_infinite_degrees_weightLogL_assumptions :
    model_infinite_degrees_weightLogL.assumptions =
      Claims.rendezvous.assumptions_infinite_degrees := rfl

/-- For every rendezvous instance `w`, the quantity of `model_infinite_degrees_weightLogL` is `w.W * Nat.log 2 w.L`, the weight times `log₂` of the label bound. Holds by `rfl`. -/
theorem model_infinite_degrees_weightLogL_q (w : RVInstance) :
    model_infinite_degrees_weightLogL.q w = w.W * Nat.log 2 w.L := rfl

/-- The rendezvous model with infinite degrees and `q = max W (log₂ L)` (Proposition 3.1). -/
noncomputable def model_infinite_degrees_maxWLogL : Model.WithNat "rvMaxWeightLogL" :=
  { modelRV Claims.rendezvous.assumptions_infinite_degrees with
    q := fun w : RVInstance => max w.W (Nat.log 2 w.L) }

/-- The underlying `Model` of `model_infinite_degrees_maxWLogL` is the infinite-degree rendezvous model `modelRV` under the variant assumptions; only the quantity `q` was added. Holds by `rfl`. -/
theorem model_infinite_degrees_maxWLogL_toModel :
    model_infinite_degrees_maxWLogL.toModel =
      modelRV Claims.rendezvous.assumptions_infinite_degrees := rfl

/-- The assumptions of `model_infinite_degrees_maxWLogL` are exactly `Claims.rendezvous.assumptions_infinite_degrees`. Holds by `rfl`. -/
theorem model_infinite_degrees_maxWLogL_assumptions :
    model_infinite_degrees_maxWLogL.assumptions =
      Claims.rendezvous.assumptions_infinite_degrees := rfl

/-- For every rendezvous instance `w`, the quantity of `model_infinite_degrees_maxWLogL` is `max w.W (Nat.log 2 w.L)`, the larger of the weight and `log₂` of the label bound. Holds by `rfl`. -/
theorem model_infinite_degrees_maxWLogL_q (w : RVInstance) :
    model_infinite_degrees_maxWLogL.q w = max w.W (Nat.log 2 w.L) := rfl

end MobilityMatters.Survey.Rendezvous.Models
