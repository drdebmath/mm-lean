module

public import MobilityMatters.Survey.Gathering.Models.Assumptions.TwoLights

@[expose] public section

/-!
# The rows of the variant `two_lights` of the family `gathering`, bound to its model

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

/-- `obligation_Das2016Lights_two_lights_0` at the variant's model `model_two_lights`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Das2016Lights_two_lights_0_at_model : Prop :=
  obligation_Das2016Lights_two_lights_0 (M := model_two_lights) (hassumptions := model_two_lights_assumptions)

theorem obligation_Das2016Lights_two_lights_0_at_model_iff : obligation_Das2016Lights_two_lights_0_at_model ↔
    obligation_Das2016Lights_two_lights_0 (M := model_two_lights) (hassumptions := model_two_lights_assumptions) :=
  Iff.rfl

/-- `obligation_Das2016Lights_two_lights_0` at the generated sibling `model_two_lights_program_lights`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Das2016Lights_two_lights_0_at_model_two_lights_program_lights : Prop :=
  obligation_Das2016Lights_two_lights_0 (M := model_two_lights_program_lights) (hassumptions := model_two_lights_program_lights_assumptions)

theorem obligation_Das2016Lights_two_lights_0_at_model_two_lights_program_lights_iff : obligation_Das2016Lights_two_lights_0_at_model_two_lights_program_lights ↔
    obligation_Das2016Lights_two_lights_0 (M := model_two_lights_program_lights) (hassumptions := model_two_lights_program_lights_assumptions) :=
  Iff.rfl

/-- `obligation_Viglietta2013Rendezvous_two_lights_1` at the variant's model `model_two_lights`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Viglietta2013Rendezvous_two_lights_1_at_model : Prop :=
  obligation_Viglietta2013Rendezvous_two_lights_1 (M := model_two_lights) (hassumptions := model_two_lights_assumptions)

theorem obligation_Viglietta2013Rendezvous_two_lights_1_at_model_iff : obligation_Viglietta2013Rendezvous_two_lights_1_at_model ↔
    obligation_Viglietta2013Rendezvous_two_lights_1 (M := model_two_lights) (hassumptions := model_two_lights_assumptions) :=
  Iff.rfl

/-- `obligation_Viglietta2013Rendezvous_two_lights_1` at the generated sibling `model_two_lights_program_lights`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Viglietta2013Rendezvous_two_lights_1_at_model_two_lights_program_lights : Prop :=
  obligation_Viglietta2013Rendezvous_two_lights_1 (M := model_two_lights_program_lights) (hassumptions := model_two_lights_program_lights_assumptions)

theorem obligation_Viglietta2013Rendezvous_two_lights_1_at_model_two_lights_program_lights_iff : obligation_Viglietta2013Rendezvous_two_lights_1_at_model_two_lights_program_lights ↔
    obligation_Viglietta2013Rendezvous_two_lights_1 (M := model_two_lights_program_lights) (hassumptions := model_two_lights_program_lights_assumptions) :=
  Iff.rfl

/-- `obligation_Heriban2018Optimally_two_lights_2` at the variant's model `model_two_lights`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Heriban2018Optimally_two_lights_2_at_model : Prop :=
  obligation_Heriban2018Optimally_two_lights_2 (M := model_two_lights) (hassumptions := model_two_lights_assumptions)

theorem obligation_Heriban2018Optimally_two_lights_2_at_model_iff : obligation_Heriban2018Optimally_two_lights_2_at_model ↔
    obligation_Heriban2018Optimally_two_lights_2 (M := model_two_lights) (hassumptions := model_two_lights_assumptions) :=
  Iff.rfl

/-- `obligation_Heriban2018Optimally_two_lights_2` at the generated sibling `model_two_lights_program_lights`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Heriban2018Optimally_two_lights_2_at_model_two_lights_program_lights : Prop :=
  obligation_Heriban2018Optimally_two_lights_2 (M := model_two_lights_program_lights) (hassumptions := model_two_lights_program_lights_assumptions)

theorem obligation_Heriban2018Optimally_two_lights_2_at_model_two_lights_program_lights_iff : obligation_Heriban2018Optimally_two_lights_2_at_model_two_lights_program_lights ↔
    obligation_Heriban2018Optimally_two_lights_2 (M := model_two_lights_program_lights) (hassumptions := model_two_lights_program_lights_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Viglietta2013Rendezvous_two_lights_0` at the variant's model `model_two_lights`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Viglietta2013Rendezvous_two_lights_0_at_model : Prop :=
  obligation_lb_Viglietta2013Rendezvous_two_lights_0 (M := model_two_lights) (hassumptions := model_two_lights_assumptions)

theorem obligation_lb_Viglietta2013Rendezvous_two_lights_0_at_model_iff : obligation_lb_Viglietta2013Rendezvous_two_lights_0_at_model ↔
    obligation_lb_Viglietta2013Rendezvous_two_lights_0 (M := model_two_lights) (hassumptions := model_two_lights_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Viglietta2013Rendezvous_two_lights_0` at the generated sibling `model_two_lights_program_lights`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Viglietta2013Rendezvous_two_lights_0_at_model_two_lights_program_lights : Prop :=
  obligation_lb_Viglietta2013Rendezvous_two_lights_0 (M := model_two_lights_program_lights) (hassumptions := model_two_lights_program_lights_assumptions)

theorem obligation_lb_Viglietta2013Rendezvous_two_lights_0_at_model_two_lights_program_lights_iff : obligation_lb_Viglietta2013Rendezvous_two_lights_0_at_model_two_lights_program_lights ↔
    obligation_lb_Viglietta2013Rendezvous_two_lights_0 (M := model_two_lights_program_lights) (hassumptions := model_two_lights_program_lights_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_colours_two_lights` at the variant's model `model_two_lights`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_two_lights_at_model : Prop :=
  obligation_optimal_colours_two_lights (M := model_two_lights) (hassumptions := model_two_lights_assumptions)

theorem obligation_optimal_colours_two_lights_at_model_iff : obligation_optimal_colours_two_lights_at_model ↔
    obligation_optimal_colours_two_lights (M := model_two_lights) (hassumptions := model_two_lights_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_colours_two_lights` at the generated sibling `model_two_lights_program_lights`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_two_lights_at_model_two_lights_program_lights : Prop :=
  obligation_optimal_colours_two_lights (M := model_two_lights_program_lights) (hassumptions := model_two_lights_program_lights_assumptions)

theorem obligation_optimal_colours_two_lights_at_model_two_lights_program_lights_iff : obligation_optimal_colours_two_lights_at_model_two_lights_program_lights ↔
    obligation_optimal_colours_two_lights (M := model_two_lights_program_lights) (hassumptions := model_two_lights_program_lights_assumptions) :=
  Iff.rfl

end Claims.gathering
