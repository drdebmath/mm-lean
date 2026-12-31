module

public import MobilityMatters.Survey.NearGathering.SsyncDisorientedModel

@[expose] public section

/-!
# The rows of the variant `ssync_disoriented` of the family `near-gathering`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.near_gathering

open MobilityMatters.Formalization
open MobilityMatters.Survey.NearGathering.SsyncDisorientedModel

/-- `obligation_Castenow2022Unifying_ssync_disoriented_0` at the variant's model `model_ssync_disoriented`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Castenow2022Unifying_ssync_disoriented_0_at_model : Prop :=
  obligation_Castenow2022Unifying_ssync_disoriented_0 (M := model_ssync_disoriented) (hassumptions := model_ssync_disoriented_assumptions)
    (delta0 := (MobilityMatters.Survey.NearGathering.SsyncDisorientedModel.modelDelta0 (1 / 2)).D)

theorem obligation_Castenow2022Unifying_ssync_disoriented_0_at_model_iff : obligation_Castenow2022Unifying_ssync_disoriented_0_at_model ↔
    obligation_Castenow2022Unifying_ssync_disoriented_0 (M := model_ssync_disoriented) (hassumptions := model_ssync_disoriented_assumptions)
    (delta0 := (MobilityMatters.Survey.NearGathering.SsyncDisorientedModel.modelDelta0 (1 / 2)).D) :=
  Iff.rfl

/-- `obligation_optimal_colours_ssync_disoriented` at the variant's model `model_ssync_disoriented`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_ssync_disoriented_at_model : Prop :=
  obligation_optimal_colours_ssync_disoriented (M := model_ssync_disoriented) (hassumptions := model_ssync_disoriented_assumptions)

theorem obligation_optimal_colours_ssync_disoriented_at_model_iff : obligation_optimal_colours_ssync_disoriented_at_model ↔
    obligation_optimal_colours_ssync_disoriented (M := model_ssync_disoriented) (hassumptions := model_ssync_disoriented_assumptions) :=
  Iff.rfl

end Claims.near_gathering
