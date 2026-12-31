module

public import MobilityMatters.Survey.Exploration.Models.Assumptions.DesignerPorts

@[expose] public section

/-!
# The rows of the variant `designer_ports` of the family `exploration`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.exploration

open MobilityMatters.Formalization
open MobilityMatters.Survey.Exploration.Models

/-- `obligation_Ilcinkas2008Ports_designer_ports_0` at the variant's model `model_designer_ports`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Ilcinkas2008Ports_designer_ports_0_at_model : Prop :=
  obligation_Ilcinkas2008Ports_designer_ports_0 (M := model_designer_ports) (hassumptions := model_designer_ports_assumptions)

theorem obligation_Ilcinkas2008Ports_designer_ports_0_at_model_iff : obligation_Ilcinkas2008Ports_designer_ports_0_at_model ↔
    obligation_Ilcinkas2008Ports_designer_ports_0 (M := model_designer_ports) (hassumptions := model_designer_ports_assumptions) :=
  Iff.rfl

/-- `obligation_Gasieniec2008Periodic_designer_ports_1` at the variant's model `model_designer_ports`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Gasieniec2008Periodic_designer_ports_1_at_model : Prop :=
  obligation_Gasieniec2008Periodic_designer_ports_1 (M := model_designer_ports) (hassumptions := model_designer_ports_assumptions)

theorem obligation_Gasieniec2008Periodic_designer_ports_1_at_model_iff : obligation_Gasieniec2008Periodic_designer_ports_1_at_model ↔
    obligation_Gasieniec2008Periodic_designer_ports_1 (M := model_designer_ports) (hassumptions := model_designer_ports_assumptions) :=
  Iff.rfl

/-- `obligation_Czyzowicz2012Periodic_designer_ports_2` at the variant's model `model_designer_ports`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Czyzowicz2012Periodic_designer_ports_2_at_model : Prop :=
  obligation_Czyzowicz2012Periodic_designer_ports_2 (M := model_designer_ports) (hassumptions := model_designer_ports_assumptions)

theorem obligation_Czyzowicz2012Periodic_designer_ports_2_at_model_iff : obligation_Czyzowicz2012Periodic_designer_ports_2_at_model ↔
    obligation_Czyzowicz2012Periodic_designer_ports_2 (M := model_designer_ports) (hassumptions := model_designer_ports_assumptions) :=
  Iff.rfl

/-- `obligation_Kosowski2012Decomposition_designer_ports_3` at the variant's model `model_designer_ports`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Kosowski2012Decomposition_designer_ports_3_at_model : Prop :=
  obligation_Kosowski2012Decomposition_designer_ports_3 (M := model_designer_ports) (hassumptions := model_designer_ports_assumptions)

theorem obligation_Kosowski2012Decomposition_designer_ports_3_at_model_iff : obligation_Kosowski2012Decomposition_designer_ports_3_at_model ↔
    obligation_Kosowski2012Decomposition_designer_ports_3 (M := model_designer_ports) (hassumptions := model_designer_ports_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Czyzowicz2012Periodic_designer_ports_0` at the variant's model `model_designer_ports`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Czyzowicz2012Periodic_designer_ports_0_at_model : Prop :=
  obligation_lb_Czyzowicz2012Periodic_designer_ports_0 (M := model_designer_ports) (hassumptions := model_designer_ports_assumptions)

theorem obligation_lb_Czyzowicz2012Periodic_designer_ports_0_at_model_iff : obligation_lb_Czyzowicz2012Periodic_designer_ports_0_at_model ↔
    obligation_lb_Czyzowicz2012Periodic_designer_ports_0 (M := model_designer_ports) (hassumptions := model_designer_ports_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_memory_designer_ports_upper` at the variant's model `model_designer_ports`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_memory_designer_ports_upper_at_model : Prop :=
  obligation_optimal_memory_designer_ports_upper (M := model_designer_ports) (hassumptions := model_designer_ports_assumptions)

theorem obligation_optimal_memory_designer_ports_upper_at_model_iff : obligation_optimal_memory_designer_ports_upper_at_model ↔
    obligation_optimal_memory_designer_ports_upper (M := model_designer_ports) (hassumptions := model_designer_ports_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_time_designer_ports` at the variant's model `model_designer_ports`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_time_designer_ports_at_model : Prop :=
  obligation_optimal_time_designer_ports (M := model_designer_ports) (hassumptions := model_designer_ports_assumptions)

theorem obligation_optimal_time_designer_ports_at_model_iff : obligation_optimal_time_designer_ports_at_model ↔
    obligation_optimal_time_designer_ports (M := model_designer_ports) (hassumptions := model_designer_ports_assumptions) :=
  Iff.rfl

end Claims.exploration
