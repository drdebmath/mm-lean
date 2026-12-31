module

public import MobilityMatters.Survey.GatheringGraphs.Models.Labelled
public import MobilityMatters.Assemble.GraphAgents.DetectingGoal

@[expose] public section

/-! GENERATED FILE, by `scripts/generate_models.py`. -/

namespace MobilityMatters.Survey.GatheringGraphs.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- Goal selection for [Bouchard2023Chatter] (hub tasks #1644 and #1365). -/
noncomputable def model_labelled_simultaneous_detecting : Model :=
  Compose.composeT axes_labelled familyGoal false
    { parts_labelled with goal := DetectingGoal.meaningSimultaneous }

end MobilityMatters.Survey.GatheringGraphs.Models
