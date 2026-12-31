module

public import MobilityMatters.Survey.GatheringGraphs.Models.Labelled
public import MobilityMatters.Assemble.GraphAgents.DetectingGoal

@[expose] public section

/-! GENERATED FILE, by `scripts/generate_models.py`. -/

namespace MobilityMatters.Survey.GatheringGraphs.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- Goal selection for [Molla2023Fast] (hub tasks #1644 and #1365). -/
noncomputable def model_labelled_detecting : Model :=
  Compose.composeT axes_labelled familyGoal false
    { parts_labelled with goal := DetectingGoal.meaning }

end MobilityMatters.Survey.GatheringGraphs.Models
