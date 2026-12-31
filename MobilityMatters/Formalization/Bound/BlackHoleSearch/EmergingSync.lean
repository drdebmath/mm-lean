module

public import MobilityMatters.Survey.BlackHoleSearch.Models.Assumptions.EmergingSync

@[expose] public section

/-!
# The rows of the variant `emerging_sync` of the family `black-hole-search`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.black_hole_search

open MobilityMatters.Formalization
open MobilityMatters.Survey.BlackHoleSearch.Models

/-- `obligation_Kaur2026Black_emerging_sync_0` at the variant's model `model_emerging_sync`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Kaur2026Black_emerging_sync_0_at_model : Prop :=
  obligation_Kaur2026Black_emerging_sync_0 (M := model_emerging_sync) (hassumptions := model_emerging_sync_assumptions)

theorem obligation_Kaur2026Black_emerging_sync_0_at_model_iff : obligation_Kaur2026Black_emerging_sync_0_at_model ↔
    obligation_Kaur2026Black_emerging_sync_0 (M := model_emerging_sync) (hassumptions := model_emerging_sync_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Bonnet2026Searching_emerging_sync_0` at the variant's model `model_emerging_sync`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Bonnet2026Searching_emerging_sync_0_at_model : Prop :=
  obligation_lb_Bonnet2026Searching_emerging_sync_0 (M := model_emerging_sync) (hassumptions := model_emerging_sync_assumptions)

theorem obligation_lb_Bonnet2026Searching_emerging_sync_0_at_model_iff : obligation_lb_Bonnet2026Searching_emerging_sync_0_at_model ↔
    obligation_lb_Bonnet2026Searching_emerging_sync_0 (M := model_emerging_sync) (hassumptions := model_emerging_sync_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_agents_emerging_sync` at the variant's model `model_emerging_sync`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_agents_emerging_sync_at_model : Prop :=
  obligation_optimal_agents_emerging_sync (M := model_emerging_sync) (hassumptions := model_emerging_sync_assumptions)

theorem obligation_optimal_agents_emerging_sync_at_model_iff : obligation_optimal_agents_emerging_sync_at_model ↔
    obligation_optimal_agents_emerging_sync (M := model_emerging_sync) (hassumptions := model_emerging_sync_assumptions) :=
  Iff.rfl

/-- `open_emerging_sync_black_hole_search_0` at the variant's model `model_emerging_sync`: a proof counts for the row only with this statement (`accept.py`). -/
def open_emerging_sync_black_hole_search_0_at_model : Prop :=
  open_emerging_sync_black_hole_search_0 (M := model_emerging_sync) (hassumptions := model_emerging_sync_assumptions)

theorem open_emerging_sync_black_hole_search_0_at_model_iff : open_emerging_sync_black_hole_search_0_at_model ↔
    open_emerging_sync_black_hole_search_0 (M := model_emerging_sync) (hassumptions := model_emerging_sync_assumptions) :=
  Iff.rfl

end Claims.black_hole_search
