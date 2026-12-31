module

public import MobilityMatters.Survey.Rendezvous.NodeLabelsPathsModel
public import MobilityMatters.Survey.Rendezvous.NodeLabelsPathsKnownModel

@[expose] public section

/-!
# The rows of the variant `node_labels_paths` of the family `rendezvous`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.rendezvous

open MobilityMatters.Formalization
open MobilityMatters.Survey.Rendezvous.Models

/-- `obligation_Miller2025Fast_node_labels_paths_0` at the variant's model `model_node_labels_paths`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Miller2025Fast_node_labels_paths_0_at_model : Prop :=
  obligation_Miller2025Fast_node_labels_paths_0 (M := model_node_labels_paths) (hassumptions := model_node_labels_paths_assumptions)
    (logMax := fun w => MobilityMatters.Assemble.GraphAgents.NodeLabelledView.logStar1 (MobilityMatters.Assemble.GraphAgents.NodeLabelledView.sigmaMax w.1))

theorem obligation_Miller2025Fast_node_labels_paths_0_at_model_iff : obligation_Miller2025Fast_node_labels_paths_0_at_model ↔
    obligation_Miller2025Fast_node_labels_paths_0 (M := model_node_labels_paths) (hassumptions := model_node_labels_paths_assumptions)
    (logMax := fun w => MobilityMatters.Assemble.GraphAgents.NodeLabelledView.logStar1 (MobilityMatters.Assemble.GraphAgents.NodeLabelledView.sigmaMax w.1)) :=
  Iff.rfl

/-- `obligation_Bourreau2026Optimal_node_labels_paths_1` at the variant's model `model_node_labels_paths`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Bourreau2026Optimal_node_labels_paths_1_at_model : Prop :=
  obligation_Bourreau2026Optimal_node_labels_paths_1 (M := model_node_labels_paths) (hassumptions := model_node_labels_paths_assumptions)
    (logMin := fun w => MobilityMatters.Assemble.GraphAgents.NodeLabelledView.logStar1 (MobilityMatters.Assemble.GraphAgents.NodeLabelledView.sigmaMin 1 w.1))

theorem obligation_Bourreau2026Optimal_node_labels_paths_1_at_model_iff : obligation_Bourreau2026Optimal_node_labels_paths_1_at_model ↔
    obligation_Bourreau2026Optimal_node_labels_paths_1 (M := model_node_labels_paths) (hassumptions := model_node_labels_paths_assumptions)
    (logMin := fun w => MobilityMatters.Assemble.GraphAgents.NodeLabelledView.logStar1 (MobilityMatters.Assemble.GraphAgents.NodeLabelledView.sigmaMin 1 w.1)) :=
  Iff.rfl

/-- `obligation_Miller2025Fast_node_labels_paths_2` at the reviewed model `model_node_labels_paths_known_distance`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`).  The agents know the start distance `d` (an algorithm is a function of `d`). -/
def obligation_Miller2025Fast_node_labels_paths_2_at_model : Prop :=
  obligation_Miller2025Fast_node_labels_paths_2 (M := model_node_labels_paths_known_distance) (hassumptions := model_node_labels_paths_known_distance_assumptions)
    (logMax := fun w => MobilityMatters.Assemble.GraphAgents.NodeLabelledView.logStar1 (MobilityMatters.Assemble.GraphAgents.NodeLabelledView.sigmaMax w.1))

theorem obligation_Miller2025Fast_node_labels_paths_2_at_model_iff : obligation_Miller2025Fast_node_labels_paths_2_at_model ↔
    obligation_Miller2025Fast_node_labels_paths_2 (M := model_node_labels_paths_known_distance) (hassumptions := model_node_labels_paths_known_distance_assumptions)
    (logMax := fun w => MobilityMatters.Assemble.GraphAgents.NodeLabelledView.logStar1 (MobilityMatters.Assemble.GraphAgents.NodeLabelledView.sigmaMax w.1)) :=
  Iff.rfl

end Claims.rendezvous
