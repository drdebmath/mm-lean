module

public import MobilityMatters.Survey.Scattering.Models.Assumptions.WeakMultiplicity
public import MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel

@[expose] public section

/-!
# The rows of the variant `weak_multiplicity` of the family `scattering`, bound to its model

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

/-- `obligation_Bramas2017RandomBit_weak_multiplicity_0` at the reviewed model `MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel.model_weak_multiplicity_coins`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Bramas2017RandomBit_weak_multiplicity_0_at_model : Prop :=
  obligation_Bramas2017RandomBit_weak_multiplicity_0 (M := MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel.model_weak_multiplicity_coins) (hassumptions := MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel.model_weak_multiplicity_coins_assumptions)

theorem obligation_Bramas2017RandomBit_weak_multiplicity_0_at_model_iff : obligation_Bramas2017RandomBit_weak_multiplicity_0_at_model ↔
    obligation_Bramas2017RandomBit_weak_multiplicity_0 (M := MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel.model_weak_multiplicity_coins) (hassumptions := MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel.model_weak_multiplicity_coins_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Bramas2017RandomBit_weak_multiplicity_0` at the reviewed model `MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel.model_weak_multiplicity_coins`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Bramas2017RandomBit_weak_multiplicity_0_at_model : Prop :=
  obligation_lb_Bramas2017RandomBit_weak_multiplicity_0 (M := MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel.model_weak_multiplicity_coins) (hassumptions := MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel.model_weak_multiplicity_coins_assumptions)

theorem obligation_lb_Bramas2017RandomBit_weak_multiplicity_0_at_model_iff : obligation_lb_Bramas2017RandomBit_weak_multiplicity_0_at_model ↔
    obligation_lb_Bramas2017RandomBit_weak_multiplicity_0 (M := MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel.model_weak_multiplicity_coins) (hassumptions := MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel.model_weak_multiplicity_coins_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Bramas2017RandomBit_weak_multiplicity_1` at the reviewed model `MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel.model_weak_multiplicity_coins`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Bramas2017RandomBit_weak_multiplicity_1_at_model : Prop :=
  obligation_lb_Bramas2017RandomBit_weak_multiplicity_1 (M := MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel.model_weak_multiplicity_coins) (hassumptions := MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel.model_weak_multiplicity_coins_assumptions)
    (programs := MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel.BitOptimal)

theorem obligation_lb_Bramas2017RandomBit_weak_multiplicity_1_at_model_iff : obligation_lb_Bramas2017RandomBit_weak_multiplicity_1_at_model ↔
    obligation_lb_Bramas2017RandomBit_weak_multiplicity_1 (M := MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel.model_weak_multiplicity_coins) (hassumptions := MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel.model_weak_multiplicity_coins_assumptions)
    (programs := MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel.BitOptimal) :=
  Iff.rfl

/-- The class of programs of `obligation_lb_Bramas2017RandomBit_weak_multiplicity_1_at_model` has a solver in `MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel.model_weak_multiplicity_coins` (`Model.ProgramsMet`). -/
def obligation_lb_Bramas2017RandomBit_weak_multiplicity_1_at_model_programs_met : Prop :=
  Model.ProgramsMet MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel.model_weak_multiplicity_coins (MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel.BitOptimal)

/-- `obligation_optimal_colours_weak_multiplicity` at the reviewed model `MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel.model_weak_multiplicity_coins`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_weak_multiplicity_at_model : Prop :=
  obligation_optimal_colours_weak_multiplicity (M := MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel.model_weak_multiplicity_coins) (hassumptions := MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel.model_weak_multiplicity_coins_assumptions)

theorem obligation_optimal_colours_weak_multiplicity_at_model_iff : obligation_optimal_colours_weak_multiplicity_at_model ↔
    obligation_optimal_colours_weak_multiplicity (M := MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel.model_weak_multiplicity_coins) (hassumptions := MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel.model_weak_multiplicity_coins_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_time_weak_multiplicity` at the reviewed model `MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel.model_weak_multiplicity_coins`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_time_weak_multiplicity_at_model : Prop :=
  obligation_optimal_time_weak_multiplicity (M := MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel.model_weak_multiplicity_coins) (hassumptions := MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel.model_weak_multiplicity_coins_assumptions)
    (programs := MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel.BitOptimal)

theorem obligation_optimal_time_weak_multiplicity_at_model_iff : obligation_optimal_time_weak_multiplicity_at_model ↔
    obligation_optimal_time_weak_multiplicity (M := MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel.model_weak_multiplicity_coins) (hassumptions := MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel.model_weak_multiplicity_coins_assumptions)
    (programs := MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel.BitOptimal) :=
  Iff.rfl

/-- The class of programs of `obligation_optimal_time_weak_multiplicity_at_model` has a solver in `MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel.model_weak_multiplicity_coins` (`Model.ProgramsMet`). -/
def obligation_optimal_time_weak_multiplicity_at_model_programs_met : Prop :=
  Model.ProgramsMet MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel.model_weak_multiplicity_coins (MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel.BitOptimal)

end Claims.scattering
