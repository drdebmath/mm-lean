module

public import MobilityMatters.Survey.Gathering.Models.Assumptions.CrashOneAxisOpaque

@[expose] public section

/-!
# The rows of the variant `crash_one_axis_opaque` of the family `gathering`, bound to its model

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

/-- `obligation_Bhagat2016Faulttolerant_crash_one_axis_opaque_0` at the variant's model `model_crash_one_axis_opaque`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Bhagat2016Faulttolerant_crash_one_axis_opaque_0_at_model : Prop :=
  obligation_Bhagat2016Faulttolerant_crash_one_axis_opaque_0 (M := model_crash_one_axis_opaque) (hassumptions := model_crash_one_axis_opaque_assumptions)

theorem obligation_Bhagat2016Faulttolerant_crash_one_axis_opaque_0_at_model_iff : obligation_Bhagat2016Faulttolerant_crash_one_axis_opaque_0_at_model ↔
    obligation_Bhagat2016Faulttolerant_crash_one_axis_opaque_0 (M := model_crash_one_axis_opaque) (hassumptions := model_crash_one_axis_opaque_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_colours_crash_one_axis_opaque` at the variant's model `model_crash_one_axis_opaque`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_crash_one_axis_opaque_at_model : Prop :=
  obligation_optimal_colours_crash_one_axis_opaque (M := model_crash_one_axis_opaque) (hassumptions := model_crash_one_axis_opaque_assumptions)

theorem obligation_optimal_colours_crash_one_axis_opaque_at_model_iff : obligation_optimal_colours_crash_one_axis_opaque_at_model ↔
    obligation_optimal_colours_crash_one_axis_opaque (M := model_crash_one_axis_opaque) (hassumptions := model_crash_one_axis_opaque_assumptions) :=
  Iff.rfl

end Claims.gathering
