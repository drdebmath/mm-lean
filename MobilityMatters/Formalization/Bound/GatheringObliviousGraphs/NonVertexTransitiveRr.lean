module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Assumptions.NonVertexTransitiveRr

@[expose] public section

/-!
# The rows of the variant `non_vertex_transitive_rr` of the family `gathering-oblivious-graphs`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.gathering_oblivious_graphs

open MobilityMatters.Formalization
open MobilityMatters.Survey.GatheringObliviousGraphs.Models

/-- `obligation_Cicerone2025NonVertexTransitive_non_vertex_transitive_rr_0` at the variant's model `model_non_vertex_transitive_rr`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Cicerone2025NonVertexTransitive_non_vertex_transitive_rr_0_at_model : Prop :=
  obligation_Cicerone2025NonVertexTransitive_non_vertex_transitive_rr_0 (M := model_non_vertex_transitive_rr) (hassumptions := model_non_vertex_transitive_rr_assumptions)
    (instances := noTerminalOrbit_non_vertex_transitive_rr)
    (occ := occ_non_vertex_transitive_rr)

theorem obligation_Cicerone2025NonVertexTransitive_non_vertex_transitive_rr_0_at_model_iff : obligation_Cicerone2025NonVertexTransitive_non_vertex_transitive_rr_0_at_model ↔
    obligation_Cicerone2025NonVertexTransitive_non_vertex_transitive_rr_0 (M := model_non_vertex_transitive_rr) (hassumptions := model_non_vertex_transitive_rr_assumptions)
    (instances := noTerminalOrbit_non_vertex_transitive_rr)
    (occ := occ_non_vertex_transitive_rr) :=
  Iff.rfl

/-- The class of instances of `obligation_Cicerone2025NonVertexTransitive_non_vertex_transitive_rr_0_at_model` has a member that `model_non_vertex_transitive_rr` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_Cicerone2025NonVertexTransitive_non_vertex_transitive_rr_0_at_model_inhabited : Prop :=
  ∃ alg : model_non_vertex_transitive_rr.Algo, ∃ w : model_non_vertex_transitive_rr.World, model_non_vertex_transitive_rr.admits alg w ∧ (noTerminalOrbit_non_vertex_transitive_rr) w

/-- `obligation_lb_Cicerone2025NonVertexTransitive_non_vertex_transitive_rr_0` at the variant's model `model_non_vertex_transitive_rr`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Cicerone2025NonVertexTransitive_non_vertex_transitive_rr_0_at_model : Prop :=
  obligation_lb_Cicerone2025NonVertexTransitive_non_vertex_transitive_rr_0 (M := model_non_vertex_transitive_rr) (hassumptions := model_non_vertex_transitive_rr_assumptions)

theorem obligation_lb_Cicerone2025NonVertexTransitive_non_vertex_transitive_rr_0_at_model_iff : obligation_lb_Cicerone2025NonVertexTransitive_non_vertex_transitive_rr_0_at_model ↔
    obligation_lb_Cicerone2025NonVertexTransitive_non_vertex_transitive_rr_0 (M := model_non_vertex_transitive_rr) (hassumptions := model_non_vertex_transitive_rr_assumptions) :=
  Iff.rfl

/-- `open_non_vertex_transitive_rr_gathering_oblivious_graphs_0` at the variant's model `model_non_vertex_transitive_rr`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def open_non_vertex_transitive_rr_gathering_oblivious_graphs_0_at_model : Prop :=
  open_non_vertex_transitive_rr_gathering_oblivious_graphs_0 (M := model_non_vertex_transitive_rr) (hassumptions := model_non_vertex_transitive_rr_assumptions)
    (instances := noTerminalOrbit_non_vertex_transitive_rr)

theorem open_non_vertex_transitive_rr_gathering_oblivious_graphs_0_at_model_iff : open_non_vertex_transitive_rr_gathering_oblivious_graphs_0_at_model ↔
    open_non_vertex_transitive_rr_gathering_oblivious_graphs_0 (M := model_non_vertex_transitive_rr) (hassumptions := model_non_vertex_transitive_rr_assumptions)
    (instances := noTerminalOrbit_non_vertex_transitive_rr) :=
  Iff.rfl

/-- The class of instances of `open_non_vertex_transitive_rr_gathering_oblivious_graphs_0_at_model` has a member that `model_non_vertex_transitive_rr` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def open_non_vertex_transitive_rr_gathering_oblivious_graphs_0_at_model_inhabited : Prop :=
  ∃ alg : model_non_vertex_transitive_rr.Algo, ∃ w : model_non_vertex_transitive_rr.World, model_non_vertex_transitive_rr.admits alg w ∧ (noTerminalOrbit_non_vertex_transitive_rr) w

end Claims.gathering_oblivious_graphs
