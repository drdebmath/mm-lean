module

public import MobilityMatters.Survey.Gathering.Models.Assumptions.LightsAsync

@[expose] public section

/-!
# The rows of the variant `lights_async` of the family `gathering`, bound to its model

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

/-- `obligation_Terai2023Gathering_lights_async_0` at the variant's model `model_lights_async`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Terai2023Gathering_lights_async_0_at_model : Prop :=
  obligation_Terai2023Gathering_lights_async_0 (M := model_lights_async) (hassumptions := model_lights_async_assumptions)

theorem obligation_Terai2023Gathering_lights_async_0_at_model_iff : obligation_Terai2023Gathering_lights_async_0_at_model ↔
    obligation_Terai2023Gathering_lights_async_0 (M := model_lights_async) (hassumptions := model_lights_async_assumptions) :=
  Iff.rfl

/-- `obligation_Nakai2021Asynchronous_lights_async_1` at the variant's model `model_lights_async`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Nakai2021Asynchronous_lights_async_1_at_model : Prop :=
  obligation_Nakai2021Asynchronous_lights_async_1 (M := model_lights_async) (hassumptions := model_lights_async_assumptions)

theorem obligation_Nakai2021Asynchronous_lights_async_1_at_model_iff : obligation_Nakai2021Asynchronous_lights_async_1_at_model ↔
    obligation_Nakai2021Asynchronous_lights_async_1 (M := model_lights_async) (hassumptions := model_lights_async_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Prencipe2007Impossibility_lights_async_0` at the variant's model `model_lights_async`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Prencipe2007Impossibility_lights_async_0_at_model : Prop :=
  obligation_lb_Prencipe2007Impossibility_lights_async_0 (M := model_lights_async) (hassumptions := model_lights_async_assumptions)

theorem obligation_lb_Prencipe2007Impossibility_lights_async_0_at_model_iff : obligation_lb_Prencipe2007Impossibility_lights_async_0_at_model ↔
    obligation_lb_Prencipe2007Impossibility_lights_async_0 (M := model_lights_async) (hassumptions := model_lights_async_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_colours_lights_async` at the variant's model `model_lights_async`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_lights_async_at_model : Prop :=
  obligation_optimal_colours_lights_async (M := model_lights_async) (hassumptions := model_lights_async_assumptions)

theorem obligation_optimal_colours_lights_async_at_model_iff : obligation_optimal_colours_lights_async_at_model ↔
    obligation_optimal_colours_lights_async (M := model_lights_async) (hassumptions := model_lights_async_assumptions) :=
  Iff.rfl

/-- `open_lights_async_gathering_0` at the variant's model `model_lights_async`: a proof counts for the row only with this statement (`accept.py`). -/
def open_lights_async_gathering_0_at_model : Prop :=
  open_lights_async_gathering_0 (M := model_lights_async) (hassumptions := model_lights_async_assumptions)

theorem open_lights_async_gathering_0_at_model_iff : open_lights_async_gathering_0_at_model ↔
    open_lights_async_gathering_0 (M := model_lights_async) (hassumptions := model_lights_async_assumptions) :=
  Iff.rfl

end Claims.gathering
