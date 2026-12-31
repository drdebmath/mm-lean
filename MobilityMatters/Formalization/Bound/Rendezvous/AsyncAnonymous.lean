module

public import MobilityMatters.Survey.Rendezvous.Models.Assumptions.AsyncAnonymous

@[expose] public section

/-!
# The rows of the variant `async_anonymous` of the family `rendezvous`, bound to its model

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

/-- `obligation_Guilbault2011Asynchronous_async_anonymous_0` at the variant's model `model_async_anonymous`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Guilbault2011Asynchronous_async_anonymous_0_at_model : Prop :=
  obligation_Guilbault2011Asynchronous_async_anonymous_0 (M := model_async_anonymous) (hassumptions := model_async_anonymous_assumptions)
    (world := rfl)

theorem obligation_Guilbault2011Asynchronous_async_anonymous_0_at_model_iff : obligation_Guilbault2011Asynchronous_async_anonymous_0_at_model ↔
    obligation_Guilbault2011Asynchronous_async_anonymous_0 (M := model_async_anonymous) (hassumptions := model_async_anonymous_assumptions)
    (world := rfl) :=
  Iff.rfl

end Claims.rendezvous
