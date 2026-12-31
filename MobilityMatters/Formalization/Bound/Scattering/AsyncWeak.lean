module

public import MobilityMatters.Survey.Scattering.Models.Assumptions.AsyncWeak
public import MobilityMatters.Survey.Scattering.AsyncWeakCoinModel

@[expose] public section

/-!
# The rows of the variant `async_weak` of the family `scattering`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.scattering

open MobilityMatters.Formalization
open MobilityMatters.Survey.Scattering.Models

/-- `obligation_Lechine2019Asynchronous_async_weak_0` at the reviewed model `MobilityMatters.Survey.Scattering.AsyncWeakCoinModel.model_async_weak_coins`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Lechine2019Asynchronous_async_weak_0_at_model : Prop :=
  obligation_Lechine2019Asynchronous_async_weak_0 (M := MobilityMatters.Survey.Scattering.AsyncWeakCoinModel.model_async_weak_coins) (hassumptions := MobilityMatters.Survey.Scattering.AsyncWeakCoinModel.model_async_weak_coins_assumptions)

theorem obligation_Lechine2019Asynchronous_async_weak_0_at_model_iff : obligation_Lechine2019Asynchronous_async_weak_0_at_model ↔
    obligation_Lechine2019Asynchronous_async_weak_0 (M := MobilityMatters.Survey.Scattering.AsyncWeakCoinModel.model_async_weak_coins) (hassumptions := MobilityMatters.Survey.Scattering.AsyncWeakCoinModel.model_async_weak_coins_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_colours_async_weak` at the reviewed model `MobilityMatters.Survey.Scattering.AsyncWeakCoinModel.model_async_weak_coins`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_async_weak_at_model : Prop :=
  obligation_optimal_colours_async_weak (M := MobilityMatters.Survey.Scattering.AsyncWeakCoinModel.model_async_weak_coins) (hassumptions := MobilityMatters.Survey.Scattering.AsyncWeakCoinModel.model_async_weak_coins_assumptions)

theorem obligation_optimal_colours_async_weak_at_model_iff : obligation_optimal_colours_async_weak_at_model ↔
    obligation_optimal_colours_async_weak (M := MobilityMatters.Survey.Scattering.AsyncWeakCoinModel.model_async_weak_coins) (hassumptions := MobilityMatters.Survey.Scattering.AsyncWeakCoinModel.model_async_weak_coins_assumptions) :=
  Iff.rfl

end Claims.scattering
