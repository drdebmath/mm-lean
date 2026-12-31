module

public import MobilityMatters.Survey.Scattering.Models.Assumptions.AsyncRigidBlind
public import MobilityMatters.Survey.Scattering.AsyncRigidBlindCoinModel

@[expose] public section

/-!
# The rows of the variant `async_rigid_blind` of the family `scattering`, bound to its model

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

/-- `obligation_Lechine2019Asynchronous_async_rigid_blind_0` at the reviewed model `MobilityMatters.Survey.Scattering.AsyncRigidBlindCoinModel.model_async_rigid_blind_coins`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Lechine2019Asynchronous_async_rigid_blind_0_at_model : Prop :=
  obligation_Lechine2019Asynchronous_async_rigid_blind_0 (M := MobilityMatters.Survey.Scattering.AsyncRigidBlindCoinModel.model_async_rigid_blind_coins) (hassumptions := MobilityMatters.Survey.Scattering.AsyncRigidBlindCoinModel.model_async_rigid_blind_coins_assumptions)

theorem obligation_Lechine2019Asynchronous_async_rigid_blind_0_at_model_iff : obligation_Lechine2019Asynchronous_async_rigid_blind_0_at_model ↔
    obligation_Lechine2019Asynchronous_async_rigid_blind_0 (M := MobilityMatters.Survey.Scattering.AsyncRigidBlindCoinModel.model_async_rigid_blind_coins) (hassumptions := MobilityMatters.Survey.Scattering.AsyncRigidBlindCoinModel.model_async_rigid_blind_coins_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_colours_async_rigid_blind` at the reviewed model `MobilityMatters.Survey.Scattering.AsyncRigidBlindCoinModel.model_async_rigid_blind_coins`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_async_rigid_blind_at_model : Prop :=
  obligation_optimal_colours_async_rigid_blind (M := MobilityMatters.Survey.Scattering.AsyncRigidBlindCoinModel.model_async_rigid_blind_coins) (hassumptions := MobilityMatters.Survey.Scattering.AsyncRigidBlindCoinModel.model_async_rigid_blind_coins_assumptions)

theorem obligation_optimal_colours_async_rigid_blind_at_model_iff : obligation_optimal_colours_async_rigid_blind_at_model ↔
    obligation_optimal_colours_async_rigid_blind (M := MobilityMatters.Survey.Scattering.AsyncRigidBlindCoinModel.model_async_rigid_blind_coins) (hassumptions := MobilityMatters.Survey.Scattering.AsyncRigidBlindCoinModel.model_async_rigid_blind_coins_assumptions) :=
  Iff.rfl

end Claims.scattering
