module

public import MobilityMatters.Survey.Scattering.Models.Assumptions.Limited
public import MobilityMatters.Survey.Scattering.LimitedCoinModel

@[expose] public section

/-!
# The rows of the variant `limited` of the family `scattering`, bound to its model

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

/-- `obligation_Izumi2018Connectivity_limited_0` at the reviewed model `MobilityMatters.Survey.Scattering.LimitedCoinModel.model_limited_coins`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Izumi2018Connectivity_limited_0_at_model : Prop :=
  obligation_Izumi2018Connectivity_limited_0 (M := MobilityMatters.Survey.Scattering.LimitedCoinModel.model_limited_coins) (hassumptions := MobilityMatters.Survey.Scattering.LimitedCoinModel.model_limited_coins_assumptions)

theorem obligation_Izumi2018Connectivity_limited_0_at_model_iff : obligation_Izumi2018Connectivity_limited_0_at_model ↔
    obligation_Izumi2018Connectivity_limited_0 (M := MobilityMatters.Survey.Scattering.LimitedCoinModel.model_limited_coins) (hassumptions := MobilityMatters.Survey.Scattering.LimitedCoinModel.model_limited_coins_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Izumi2018Connectivity_limited_0` at the reviewed model `MobilityMatters.Survey.Scattering.LimitedCoinModel.model_limited_coins`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Izumi2018Connectivity_limited_0_at_model : Prop :=
  obligation_lb_Izumi2018Connectivity_limited_0 (M := MobilityMatters.Survey.Scattering.LimitedCoinModel.model_limited_coins) (hassumptions := MobilityMatters.Survey.Scattering.LimitedCoinModel.model_limited_coins_assumptions)

theorem obligation_lb_Izumi2018Connectivity_limited_0_at_model_iff : obligation_lb_Izumi2018Connectivity_limited_0_at_model ↔
    obligation_lb_Izumi2018Connectivity_limited_0 (M := MobilityMatters.Survey.Scattering.LimitedCoinModel.model_limited_coins) (hassumptions := MobilityMatters.Survey.Scattering.LimitedCoinModel.model_limited_coins_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Izumi2018Connectivity_limited_1` at the reviewed model `MobilityMatters.Survey.Scattering.LimitedCoinModel.model_limited_coins`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Izumi2018Connectivity_limited_1_at_model : Prop :=
  obligation_lb_Izumi2018Connectivity_limited_1 (M := MobilityMatters.Survey.Scattering.LimitedCoinModel.model_limited_coins) (hassumptions := MobilityMatters.Survey.Scattering.LimitedCoinModel.model_limited_coins_assumptions)

theorem obligation_lb_Izumi2018Connectivity_limited_1_at_model_iff : obligation_lb_Izumi2018Connectivity_limited_1_at_model ↔
    obligation_lb_Izumi2018Connectivity_limited_1 (M := MobilityMatters.Survey.Scattering.LimitedCoinModel.model_limited_coins) (hassumptions := MobilityMatters.Survey.Scattering.LimitedCoinModel.model_limited_coins_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_colours_limited` at the reviewed model `MobilityMatters.Survey.Scattering.LimitedCoinModel.model_limited_coins`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_limited_at_model : Prop :=
  obligation_optimal_colours_limited (M := MobilityMatters.Survey.Scattering.LimitedCoinModel.model_limited_coins) (hassumptions := MobilityMatters.Survey.Scattering.LimitedCoinModel.model_limited_coins_assumptions)

theorem obligation_optimal_colours_limited_at_model_iff : obligation_optimal_colours_limited_at_model ↔
    obligation_optimal_colours_limited (M := MobilityMatters.Survey.Scattering.LimitedCoinModel.model_limited_coins) (hassumptions := MobilityMatters.Survey.Scattering.LimitedCoinModel.model_limited_coins_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_time_limited_lower` at the reviewed model `MobilityMatters.Survey.Scattering.LimitedCoinModel.model_limited_coins`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_time_limited_lower_at_model : Prop :=
  obligation_optimal_time_limited_lower (M := MobilityMatters.Survey.Scattering.LimitedCoinModel.model_limited_coins) (hassumptions := MobilityMatters.Survey.Scattering.LimitedCoinModel.model_limited_coins_assumptions)

theorem obligation_optimal_time_limited_lower_at_model_iff : obligation_optimal_time_limited_lower_at_model ↔
    obligation_optimal_time_limited_lower (M := MobilityMatters.Survey.Scattering.LimitedCoinModel.model_limited_coins) (hassumptions := MobilityMatters.Survey.Scattering.LimitedCoinModel.model_limited_coins_assumptions) :=
  Iff.rfl

end Claims.scattering
