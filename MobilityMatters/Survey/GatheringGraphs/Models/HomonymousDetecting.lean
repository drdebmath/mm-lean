module

public import MobilityMatters.Survey.GatheringGraphs.Models.Homonymous
public import MobilityMatters.Assemble.GraphAgents.DetectingGoal

@[expose] public section

/-! GENERATED FILE, by `scripts/generate_models.py`. -/

namespace MobilityMatters.Survey.GatheringGraphs.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- Goal selection for [Devismes2026Homonymous] (hub tasks #1644 and #1365). -/
noncomputable def model_homonymous_detecting : Model :=
  Compose.composeT axes_homonymous familyGoal false
    { parts_homonymous with goal := DetectingGoal.meaningSimultaneous }

end MobilityMatters.Survey.GatheringGraphs.Models
