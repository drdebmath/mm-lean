module

public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.RingAsyncPerpetualCrashPhi2

@[expose] public section

/-!
# The rows of the variant `ring_async_perpetual_crash_phi2` of the family `exploration-luminous`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.exploration_luminous

open MobilityMatters.Formalization
open MobilityMatters.Survey.ExplorationLuminous.Models

/-- `obligation_Ooshita2024Crash_ring_async_perpetual_crash_phi2_0` at the variant's model `model_ring_async_perpetual_crash_phi2`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Ooshita2024Crash_ring_async_perpetual_crash_phi2_0_at_model : Prop :=
  obligation_Ooshita2024Crash_ring_async_perpetual_crash_phi2_0 (M := model_ring_async_perpetual_crash_phi2) (hassumptions := model_ring_async_perpetual_crash_phi2_assumptions)

theorem obligation_Ooshita2024Crash_ring_async_perpetual_crash_phi2_0_at_model_iff : obligation_Ooshita2024Crash_ring_async_perpetual_crash_phi2_0_at_model ↔
    obligation_Ooshita2024Crash_ring_async_perpetual_crash_phi2_0 (M := model_ring_async_perpetual_crash_phi2) (hassumptions := model_ring_async_perpetual_crash_phi2_assumptions) :=
  Iff.rfl

end Claims.exploration_luminous
