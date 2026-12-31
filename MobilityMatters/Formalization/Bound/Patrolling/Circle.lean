module

public import MobilityMatters.Survey.Patrolling.Models.Assumptions.Circle

@[expose] public section

/-!
# The rows of the variant `circle` of the family `patrolling`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.patrolling

open MobilityMatters.Formalization
open MobilityMatters.Survey.Patrolling.Models

/-- `obligation_Czyzowicz2011Patrolling_circle_0` at the variant's model `model_circle`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Czyzowicz2011Patrolling_circle_0_at_model : Prop :=
  obligation_Czyzowicz2011Patrolling_circle_0 (M := model_circle) (hassumptions := model_circle_assumptions)

theorem obligation_Czyzowicz2011Patrolling_circle_0_at_model_iff : obligation_Czyzowicz2011Patrolling_circle_0_at_model ↔
    obligation_Czyzowicz2011Patrolling_circle_0 (M := model_circle) (hassumptions := model_circle_assumptions) :=
  Iff.rfl

/-- `obligation_Dumitrescu2014Fence_circle_1` at the variant's model `model_circle`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Dumitrescu2014Fence_circle_1_at_model : Prop :=
  obligation_Dumitrescu2014Fence_circle_1 (M := model_circle) (hassumptions := model_circle_assumptions)

theorem obligation_Dumitrescu2014Fence_circle_1_at_model_iff : obligation_Dumitrescu2014Fence_circle_1_at_model ↔
    obligation_Dumitrescu2014Fence_circle_1 (M := model_circle) (hassumptions := model_circle_assumptions) :=
  Iff.rfl

/-- `obligation_Kawamura2020Simple_circle_2` at the variant's model `model_circle`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Kawamura2020Simple_circle_2_at_model : Prop :=
  obligation_Kawamura2020Simple_circle_2 (M := model_circle) (hassumptions := model_circle_assumptions)

theorem obligation_Kawamura2020Simple_circle_2_at_model_iff : obligation_Kawamura2020Simple_circle_2_at_model ↔
    obligation_Kawamura2020Simple_circle_2 (M := model_circle) (hassumptions := model_circle_assumptions) :=
  Iff.rfl

/-- `obligation_Haeupler2019Optimal_circle_3` at the variant's model `model_circle`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Haeupler2019Optimal_circle_3_at_model : Prop :=
  obligation_Haeupler2019Optimal_circle_3 (M := model_circle) (hassumptions := model_circle_assumptions)

theorem obligation_Haeupler2019Optimal_circle_3_at_model_iff : obligation_Haeupler2019Optimal_circle_3_at_model ↔
    obligation_Haeupler2019Optimal_circle_3 (M := model_circle) (hassumptions := model_circle_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Czyzowicz2011Patrolling_circle_0` at the variant's model `model_circle`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Czyzowicz2011Patrolling_circle_0_at_model : Prop :=
  obligation_lb_Czyzowicz2011Patrolling_circle_0 (M := model_circle) (hassumptions := model_circle_assumptions)

theorem obligation_lb_Czyzowicz2011Patrolling_circle_0_at_model_iff : obligation_lb_Czyzowicz2011Patrolling_circle_0_at_model ↔
    obligation_lb_Czyzowicz2011Patrolling_circle_0 (M := model_circle) (hassumptions := model_circle_assumptions) :=
  Iff.rfl

end Claims.patrolling
