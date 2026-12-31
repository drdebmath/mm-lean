module

public import MobilityMatters.Survey.PatternFormation.Models.Assumptions.Chirality
public import MobilityMatters.Survey.PatternFormation.Goal

@[expose] public section

/-!
# The rows of the variant `chirality` of the family `pattern-formation`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.pattern_formation

open MobilityMatters.Formalization
open MobilityMatters.Survey.PatternFormation.Models

/-- `obligation_Cicerone2021Solving_chirality_0` at the variant's model `model_chirality`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Cicerone2021Solving_chirality_0_at_model : Prop :=
  obligation_Cicerone2021Solving_chirality_0 (M := model_chirality) (hassumptions := model_chirality_assumptions)
    (instances := fun w => MobilityMatters.Survey.PatternFormation.ChiralityFormable w.1.2.start w.1.2.pattern)

theorem obligation_Cicerone2021Solving_chirality_0_at_model_iff : obligation_Cicerone2021Solving_chirality_0_at_model ↔
    obligation_Cicerone2021Solving_chirality_0 (M := model_chirality) (hassumptions := model_chirality_assumptions)
    (instances := fun w => MobilityMatters.Survey.PatternFormation.ChiralityFormable w.1.2.start w.1.2.pattern) :=
  Iff.rfl

/-- The class of instances of `obligation_Cicerone2021Solving_chirality_0_at_model` has a member that `model_chirality` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_Cicerone2021Solving_chirality_0_at_model_inhabited : Prop :=
  ∃ alg : model_chirality.Algo, ∃ w : model_chirality.World, model_chirality.admits alg w ∧ (fun w => MobilityMatters.Survey.PatternFormation.ChiralityFormable w.1.2.start w.1.2.pattern) w

/-- `obligation_Cicerone2020Methodology_chirality_1` at the variant's model `model_chirality`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Cicerone2020Methodology_chirality_1_at_model : Prop :=
  obligation_Cicerone2020Methodology_chirality_1 (M := model_chirality) (hassumptions := model_chirality_assumptions)
    (instances := fun w => MobilityMatters.Survey.PatternFormation.ChiralityFormable w.1.2.start w.1.2.pattern)

theorem obligation_Cicerone2020Methodology_chirality_1_at_model_iff : obligation_Cicerone2020Methodology_chirality_1_at_model ↔
    obligation_Cicerone2020Methodology_chirality_1 (M := model_chirality) (hassumptions := model_chirality_assumptions)
    (instances := fun w => MobilityMatters.Survey.PatternFormation.ChiralityFormable w.1.2.start w.1.2.pattern) :=
  Iff.rfl

/-- The class of instances of `obligation_Cicerone2020Methodology_chirality_1_at_model` has a member that `model_chirality` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_Cicerone2020Methodology_chirality_1_at_model_inhabited : Prop :=
  ∃ alg : model_chirality.Algo, ∃ w : model_chirality.World, model_chirality.admits alg w ∧ (fun w => MobilityMatters.Survey.PatternFormation.ChiralityFormable w.1.2.start w.1.2.pattern) w

/-- `obligation_Dieudonne2010Leader_chirality_2` at the variant's model `model_chirality`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Dieudonne2010Leader_chirality_2_at_model : Prop :=
  obligation_Dieudonne2010Leader_chirality_2 (M := model_chirality) (hassumptions := model_chirality_assumptions)
    (instances := fun w => MobilityMatters.Survey.PatternFormation.DieudonneClass w.1.2.start w.1.2.pattern)

theorem obligation_Dieudonne2010Leader_chirality_2_at_model_iff : obligation_Dieudonne2010Leader_chirality_2_at_model ↔
    obligation_Dieudonne2010Leader_chirality_2 (M := model_chirality) (hassumptions := model_chirality_assumptions)
    (instances := fun w => MobilityMatters.Survey.PatternFormation.DieudonneClass w.1.2.start w.1.2.pattern) :=
  Iff.rfl

/-- The class of instances of `obligation_Dieudonne2010Leader_chirality_2_at_model` has a member that `model_chirality` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_Dieudonne2010Leader_chirality_2_at_model_inhabited : Prop :=
  ∃ alg : model_chirality.Algo, ∃ w : model_chirality.World, model_chirality.admits alg w ∧ (fun w => MobilityMatters.Survey.PatternFormation.DieudonneClass w.1.2.start w.1.2.pattern) w

/-- `obligation_optimal_colours_chirality` at the variant's model `model_chirality`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_chirality_at_model : Prop :=
  obligation_optimal_colours_chirality (M := model_chirality) (hassumptions := model_chirality_assumptions)
    (instances := fun w => MobilityMatters.Survey.PatternFormation.ChiralityFormable w.1.2.start w.1.2.pattern)

theorem obligation_optimal_colours_chirality_at_model_iff : obligation_optimal_colours_chirality_at_model ↔
    obligation_optimal_colours_chirality (M := model_chirality) (hassumptions := model_chirality_assumptions)
    (instances := fun w => MobilityMatters.Survey.PatternFormation.ChiralityFormable w.1.2.start w.1.2.pattern) :=
  Iff.rfl

/-- The class of instances of `obligation_optimal_colours_chirality_at_model` has a member that `model_chirality` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_optimal_colours_chirality_at_model_inhabited : Prop :=
  ∃ alg : model_chirality.Algo, ∃ w : model_chirality.World, model_chirality.admits alg w ∧ (fun w => MobilityMatters.Survey.PatternFormation.ChiralityFormable w.1.2.start w.1.2.pattern) w

end Claims.pattern_formation
