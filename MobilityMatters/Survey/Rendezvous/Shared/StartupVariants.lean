module

public import MobilityMatters.Survey.Rendezvous.Shared.StartupModel
public import MobilityMatters.Survey.Rendezvous.Models.Assumptions.Labelled
public import MobilityMatters.Survey.Rendezvous.Models.Assumptions.LabelledTrees

@[expose] public section

/-!
# The labelled variants whose agents appear only at their start round (hub task #7305)

NOT GENERATED. `Shared.Startup.composeStartup` at the axes and parts of the variants `labelled` and
`labelled-trees`. The bound rows (`ROW_BINDINGS` in `scripts/formalize.py`) read the models from this
module, which imports no proof. The proofs are in `LabelledStartup.lean` and
`LabelledTreesStartup.lean`.
-/

namespace MobilityMatters.Survey.Rendezvous.LabelledStartup

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Rendezvous.Models
  MobilityMatters.Survey.Rendezvous.Shared.Startup

/-- **Labelled agents, an agent appears only at its start round** ([Pattanayak2026Rendezvous] §1.2,
PDF p.2). -/
noncomputable def model_labelled_startup : Model :=
  composeStartup axes_labelled familyGoal parts_labelled

/-- The model has the assumptions the survey records for the variant. -/
theorem model_labelled_startup_assumptions :
    model_labelled_startup.assumptions = Claims.rendezvous.assumptions_labelled :=
  model_labelled_assumptions

end MobilityMatters.Survey.Rendezvous.LabelledStartup

namespace MobilityMatters.Survey.Rendezvous.LabelledTreesStartup

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Rendezvous.Models
  MobilityMatters.Survey.Rendezvous.Shared.Startup

/-- **Labelled agents in trees, an agent appears only at its start round**
([Dessmark2006Deterministic] §1.1, PDF p.2). -/
noncomputable def model_labelled_trees_startup : Model :=
  composeStartup axes_labelled_trees familyGoal parts_labelled_trees

/-- The model has the assumptions the survey records for the variant. -/
theorem model_labelled_trees_startup_assumptions :
    model_labelled_trees_startup.assumptions = Claims.rendezvous.assumptions_labelled_trees :=
  model_labelled_trees_assumptions

end MobilityMatters.Survey.Rendezvous.LabelledTreesStartup
