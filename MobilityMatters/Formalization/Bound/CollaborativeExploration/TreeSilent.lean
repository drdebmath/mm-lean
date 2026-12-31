module

public import MobilityMatters.Survey.CollaborativeExploration.Models.Assumptions.TreeSilent
public import MobilityMatters.Assemble.CollaborativeExploration
public import MobilityMatters.Survey.CollaborativeExploration.TreeSilentPrecondition

@[expose] public section

/-!
# The rows of the variant `tree_silent` of the family `collaborative-exploration`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.collaborative_exploration

open MobilityMatters.Formalization
open MobilityMatters.Survey.CollaborativeExploration.Models

/-- `obligation_Fraigniaud2006Collective_tree_silent_0` at the variant's model `model_tree_silent`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Fraigniaud2006Collective_tree_silent_0_at_model : Prop :=
  obligation_Fraigniaud2006Collective_tree_silent_0 (M := model_tree_silent) (hassumptions := model_tree_silent_assumptions)
    (measures := MobilityMatters.Assemble.CollaborativeExploration.measures axes_tree_silent (by decide))

theorem obligation_Fraigniaud2006Collective_tree_silent_0_at_model_iff : obligation_Fraigniaud2006Collective_tree_silent_0_at_model ↔
    obligation_Fraigniaud2006Collective_tree_silent_0 (M := model_tree_silent) (hassumptions := model_tree_silent_assumptions)
    (measures := MobilityMatters.Assemble.CollaborativeExploration.measures axes_tree_silent (by decide)) :=
  Iff.rfl

/-- `obligation_lb_Fraigniaud2006Collective_tree_silent_0` at the variant's model `model_tree_silent`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Fraigniaud2006Collective_tree_silent_0_at_model : Prop :=
  obligation_lb_Fraigniaud2006Collective_tree_silent_0 (M := model_tree_silent) (hassumptions := model_tree_silent_assumptions)
    (measures := MobilityMatters.Assemble.CollaborativeExploration.measures axes_tree_silent (by decide))
    (programs := MobilityMatters.Survey.CollaborativeExploration.TreeSilentPrecondition.countBlindClass)

theorem obligation_lb_Fraigniaud2006Collective_tree_silent_0_at_model_iff : obligation_lb_Fraigniaud2006Collective_tree_silent_0_at_model ↔
    obligation_lb_Fraigniaud2006Collective_tree_silent_0 (M := model_tree_silent) (hassumptions := model_tree_silent_assumptions)
    (measures := MobilityMatters.Assemble.CollaborativeExploration.measures axes_tree_silent (by decide))
    (programs := MobilityMatters.Survey.CollaborativeExploration.TreeSilentPrecondition.countBlindClass) :=
  Iff.rfl

/-- The class of programs of `obligation_lb_Fraigniaud2006Collective_tree_silent_0_at_model` has a solver in `model_tree_silent` (`Model.ProgramsMet`). -/
def obligation_lb_Fraigniaud2006Collective_tree_silent_0_at_model_programs_met : Prop :=
  Model.ProgramsMet model_tree_silent (MobilityMatters.Survey.CollaborativeExploration.TreeSilentPrecondition.countBlindClass)

/-- `obligation_optimal_time_tree_silent` at the variant's model `model_tree_silent`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_time_tree_silent_at_model : Prop :=
  obligation_optimal_time_tree_silent (M := model_tree_silent) (hassumptions := model_tree_silent_assumptions)
    (measures := MobilityMatters.Assemble.CollaborativeExploration.measures axes_tree_silent (by decide))
    (programs := MobilityMatters.Survey.CollaborativeExploration.TreeSilentPrecondition.countBlindClass)

theorem obligation_optimal_time_tree_silent_at_model_iff : obligation_optimal_time_tree_silent_at_model ↔
    obligation_optimal_time_tree_silent (M := model_tree_silent) (hassumptions := model_tree_silent_assumptions)
    (measures := MobilityMatters.Assemble.CollaborativeExploration.measures axes_tree_silent (by decide))
    (programs := MobilityMatters.Survey.CollaborativeExploration.TreeSilentPrecondition.countBlindClass) :=
  Iff.rfl

/-- The class of programs of `obligation_optimal_time_tree_silent_at_model` has a solver in `model_tree_silent` (`Model.ProgramsMet`). -/
def obligation_optimal_time_tree_silent_at_model_programs_met : Prop :=
  Model.ProgramsMet model_tree_silent (MobilityMatters.Survey.CollaborativeExploration.TreeSilentPrecondition.countBlindClass)

end Claims.collaborative_exploration
