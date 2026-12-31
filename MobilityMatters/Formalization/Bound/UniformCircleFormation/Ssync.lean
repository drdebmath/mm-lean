module

public import MobilityMatters.Survey.UniformCircleFormation.Models.Assumptions.Ssync

@[expose] public section

/-!
# The rows of the variant `ssync` of the family `uniform-circle-formation`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.uniform_circle_formation

open MobilityMatters.Formalization
open MobilityMatters.Survey.UniformCircleFormation.Models

/-- `obligation_Dieudonne2008Circle_ssync_0` at the variant's model `model_ssync`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Dieudonne2008Circle_ssync_0_at_model : Prop :=
  obligation_Dieudonne2008Circle_ssync_0 (M := model_ssync) (hassumptions := model_ssync_assumptions)

theorem obligation_Dieudonne2008Circle_ssync_0_at_model_iff : obligation_Dieudonne2008Circle_ssync_0_at_model ↔
    obligation_Dieudonne2008Circle_ssync_0 (M := model_ssync) (hassumptions := model_ssync_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_colours_ssync` at the variant's model `model_ssync`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_ssync_at_model : Prop :=
  obligation_optimal_colours_ssync (M := model_ssync) (hassumptions := model_ssync_assumptions)

theorem obligation_optimal_colours_ssync_at_model_iff : obligation_optimal_colours_ssync_at_model ↔
    obligation_optimal_colours_ssync (M := model_ssync) (hassumptions := model_ssync_assumptions) :=
  Iff.rfl

end Claims.uniform_circle_formation
