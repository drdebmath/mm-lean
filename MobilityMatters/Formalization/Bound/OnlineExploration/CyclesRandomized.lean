module

public import MobilityMatters.Survey.OnlineExploration.VisitingModels

@[expose] public section

/-!
# The rows of the variant `cycles_randomized` of the family `online-exploration`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.online_exploration

open MobilityMatters.Formalization
open MobilityMatters.Survey.OnlineExploration.VisitingModels

/-- `obligation_Baligacs2026Randomization_cycles_randomized_0` at the variant's model `model_cycles_randomized`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Baligacs2026Randomization_cycles_randomized_0_at_model : Prop :=
  obligation_Baligacs2026Randomization_cycles_randomized_0 (M := model_cycles_randomized) (hassumptions := model_cycles_randomized_assumptions)

theorem obligation_Baligacs2026Randomization_cycles_randomized_0_at_model_iff : obligation_Baligacs2026Randomization_cycles_randomized_0_at_model ↔
    obligation_Baligacs2026Randomization_cycles_randomized_0 (M := model_cycles_randomized) (hassumptions := model_cycles_randomized_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Baligacs2026Randomization_cycles_randomized_0` at the variant's model `model_cycles_randomized`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Baligacs2026Randomization_cycles_randomized_0_at_model : Prop :=
  obligation_lb_Baligacs2026Randomization_cycles_randomized_0 (M := model_cycles_randomized) (hassumptions := model_cycles_randomized_assumptions)

theorem obligation_lb_Baligacs2026Randomization_cycles_randomized_0_at_model_iff : obligation_lb_Baligacs2026Randomization_cycles_randomized_0_at_model ↔
    obligation_lb_Baligacs2026Randomization_cycles_randomized_0 (M := model_cycles_randomized) (hassumptions := model_cycles_randomized_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Baligacs2026Randomization_cycles_randomized_1` at the variant's model `model_cycles_randomized`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Baligacs2026Randomization_cycles_randomized_1_at_model : Prop :=
  obligation_lb_Baligacs2026Randomization_cycles_randomized_1 (M := model_cycles_randomized) (hassumptions := model_cycles_randomized_assumptions)
    (programs := MobilityMatters.Survey.OnlineExploration.VisitingModels.ForwardGreedy)

theorem obligation_lb_Baligacs2026Randomization_cycles_randomized_1_at_model_iff : obligation_lb_Baligacs2026Randomization_cycles_randomized_1_at_model ↔
    obligation_lb_Baligacs2026Randomization_cycles_randomized_1 (M := model_cycles_randomized) (hassumptions := model_cycles_randomized_assumptions)
    (programs := MobilityMatters.Survey.OnlineExploration.VisitingModels.ForwardGreedy) :=
  Iff.rfl

/-- The class of programs of `obligation_lb_Baligacs2026Randomization_cycles_randomized_1_at_model` has a solver in `model_cycles_randomized` (`Model.ProgramsMet`). -/
def obligation_lb_Baligacs2026Randomization_cycles_randomized_1_at_model_programs_met : Prop :=
  Model.ProgramsMet model_cycles_randomized (MobilityMatters.Survey.OnlineExploration.VisitingModels.ForwardGreedy)

end Claims.online_exploration
