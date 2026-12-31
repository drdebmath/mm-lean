module

public import MobilityMatters.Survey.Gathering.Models.Assumptions.TwoFstaAsync

@[expose] public section

/-!
# The rows of the variant `two_fsta_async` of the family `gathering`, bound to its model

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

/-- `obligation_lb_Otaka2026TwoState_two_fsta_async_0` at the variant's model `model_two_fsta_async`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Otaka2026TwoState_two_fsta_async_0_at_model : Prop :=
  obligation_lb_Otaka2026TwoState_two_fsta_async_0 (M := model_two_fsta_async) (hassumptions := model_two_fsta_async_assumptions)

theorem obligation_lb_Otaka2026TwoState_two_fsta_async_0_at_model_iff : obligation_lb_Otaka2026TwoState_two_fsta_async_0_at_model ↔
    obligation_lb_Otaka2026TwoState_two_fsta_async_0 (M := model_two_fsta_async) (hassumptions := model_two_fsta_async_assumptions) :=
  Iff.rfl

/-- `open_two_fsta_async_gathering_0` at the variant's model `model_two_fsta_async`: a proof counts for the row only with this statement (`accept.py`). -/
def open_two_fsta_async_gathering_0_at_model : Prop :=
  open_two_fsta_async_gathering_0 (M := model_two_fsta_async) (hassumptions := model_two_fsta_async_assumptions)

theorem open_two_fsta_async_gathering_0_at_model_iff : open_two_fsta_async_gathering_0_at_model ↔
    open_two_fsta_async_gathering_0 (M := model_two_fsta_async) (hassumptions := model_two_fsta_async_assumptions) :=
  Iff.rfl

end Claims.gathering
