module

public import MobilityMatters.Assemble.GraphAgents.TemporalBudget
public import MobilityMatters.Formalization.Claims.DynamicExploration.Temporal

@[expose] public section

/-!
# The model of the variant `temporal` of `dynamic-exploration`

HAND-WRITTEN, bound by `HAND_WRITTEN_BINDINGS` of `scripts/formalize.py`. The model is the one of hub
task 63, `TemporalBudget.temporalBudgetModel` ([Gotoh2021Dynamic] §2 and §3.1, pp. 3-5): perpetual
exploration by anonymous agents with whiteboards, against every temporally connected temporal graph on
the footprint with at most `eta` transient edges. The audit of hub task 842 found the three rows of the
variant faithful to Theorems 3, 5 and 6 (pp. 5-7) at this model. Not modelled: the semi-synchronous
scheduler and the `O(log deg v)` bound on the whiteboards.

| source | Lean | status |
|---|---|---|
| the model of the variant | `model_temporal` | DEFINED |
| the survey's assumptions | `model_temporal_assumptions` | PROVED |
-/

namespace MobilityMatters.Survey.DynamicExploration.TemporalModel

open MobilityMatters.Formalization

/-- The model of the variant "Temporally connected graphs, arbitrary topology": the temporal-budget
model of hub task 63. -/
noncomputable abbrev model_temporal : Model :=
  MobilityMatters.Assemble.GraphAgents.TemporalBudget.temporalBudgetModel

/-- The model carries the assumptions that the survey records for the variant. -/
theorem model_temporal_assumptions :
    model_temporal.assumptions = Claims.dynamic_exploration.assumptions_temporal := rfl

end MobilityMatters.Survey.DynamicExploration.TemporalModel
