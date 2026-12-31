module

public import MobilityMatters.Survey.Gathering.Models.Assumptions.LimitedOneAxis

@[expose] public section

/-!
# The rows of the variant `limited_one_axis` of the family `gathering`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.gathering

open MobilityMatters.Formalization
open MobilityMatters.Survey.Gathering.Models

/-- `obligation_Poudel2021TimeOptimal_limited_one_axis_0` at the variant's model `model_limited_one_axis`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Poudel2021TimeOptimal_limited_one_axis_0_at_model : Prop :=
  obligation_Poudel2021TimeOptimal_limited_one_axis_0 (M := model_limited_one_axis) (hassumptions := model_limited_one_axis_assumptions)

theorem obligation_Poudel2021TimeOptimal_limited_one_axis_0_at_model_iff : obligation_Poudel2021TimeOptimal_limited_one_axis_0_at_model ↔
    obligation_Poudel2021TimeOptimal_limited_one_axis_0 (M := model_limited_one_axis) (hassumptions := model_limited_one_axis_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_colours_limited_one_axis` at the variant's model `model_limited_one_axis`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_limited_one_axis_at_model : Prop :=
  obligation_optimal_colours_limited_one_axis (M := model_limited_one_axis) (hassumptions := model_limited_one_axis_assumptions)

theorem obligation_optimal_colours_limited_one_axis_at_model_iff : obligation_optimal_colours_limited_one_axis_at_model ↔
    obligation_optimal_colours_limited_one_axis (M := model_limited_one_axis) (hassumptions := model_limited_one_axis_assumptions) :=
  Iff.rfl

/-- `open_limited_one_axis_gathering_0` at the variant's model `model_limited_one_axis`: a proof counts for the row only with this statement (`accept.py`). -/
def open_limited_one_axis_gathering_0_at_model : Prop :=
  open_limited_one_axis_gathering_0 (M := model_limited_one_axis) (hassumptions := model_limited_one_axis_assumptions)

theorem open_limited_one_axis_gathering_0_at_model_iff : open_limited_one_axis_gathering_0_at_model ↔
    open_limited_one_axis_gathering_0 (M := model_limited_one_axis) (hassumptions := model_limited_one_axis_assumptions) :=
  Iff.rfl

end Claims.gathering
