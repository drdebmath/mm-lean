module

public import MobilityMatters.Survey.GatheringGraphs.Models.Assumptions.Labelled

@[expose] public section

/-!
# The rows of the variant `labelled` of the family `gathering-graphs`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.gathering_graphs

open MobilityMatters.Formalization
open MobilityMatters.Survey.GatheringGraphs.Models

/-- `obligation_lb_Pattanayak2026Rendezvous_labelled_0` at the variant's model `model_labelled`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Pattanayak2026Rendezvous_labelled_0_at_model : Prop :=
  obligation_lb_Pattanayak2026Rendezvous_labelled_0 (M := model_labelled) (hassumptions := model_labelled_assumptions)

theorem obligation_lb_Pattanayak2026Rendezvous_labelled_0_at_model_iff : obligation_lb_Pattanayak2026Rendezvous_labelled_0_at_model ↔
    obligation_lb_Pattanayak2026Rendezvous_labelled_0 (M := model_labelled) (hassumptions := model_labelled_assumptions) :=
  Iff.rfl

end Claims.gathering_graphs
