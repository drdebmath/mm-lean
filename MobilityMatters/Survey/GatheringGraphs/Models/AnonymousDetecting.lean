module

public import MobilityMatters.Survey.GatheringGraphs.Models.Anonymous
public import MobilityMatters.Assemble.GraphAgents.DetectingGoal

@[expose] public section

/-! GENERATED FILE, by `scripts/generate_models.py`. -/

namespace MobilityMatters.Survey.GatheringGraphs.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- Goal selection for [Dieudonne2016Anonymous] (hub tasks #1644 and #1365). -/
noncomputable def model_anonymous_detecting : Model :=
  Compose.composeT axes_anonymous familyGoal false
    { parts_anonymous with goal := DetectingGoal.meaning }

end MobilityMatters.Survey.GatheringGraphs.Models
