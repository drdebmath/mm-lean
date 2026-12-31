module

public import MobilityMatters.Survey.PatternFormation.Models.Assumptions.Limited
public import MobilityMatters.Survey.PatternFormation.Goal

@[expose] public section

/-!
# The rows of the variant `limited` of the family `pattern-formation`, bound to its model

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

/-- `obligation_Hahn2024Large_limited_0` at the variant's model `model_limited`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Hahn2024Large_limited_0_at_model : Prop :=
  obligation_Hahn2024Large_limited_0 (M := model_limited) (hassumptions := model_limited_assumptions)
    (instances := fun w => (∀ i j, dist (w.1.2.start i) (w.1.2.start j) ≤ 1) ∧ MobilityMatters.Survey.PatternFormation.SymmetricityDivides w.1.2.start w.1.2.pattern ∧ MobilityMatters.Survey.PatternFormation.UnitDiscConnected w.1.2.pattern)

theorem obligation_Hahn2024Large_limited_0_at_model_iff : obligation_Hahn2024Large_limited_0_at_model ↔
    obligation_Hahn2024Large_limited_0 (M := model_limited) (hassumptions := model_limited_assumptions)
    (instances := fun w => (∀ i j, dist (w.1.2.start i) (w.1.2.start j) ≤ 1) ∧ MobilityMatters.Survey.PatternFormation.SymmetricityDivides w.1.2.start w.1.2.pattern ∧ MobilityMatters.Survey.PatternFormation.UnitDiscConnected w.1.2.pattern) :=
  Iff.rfl

/-- The class of instances of `obligation_Hahn2024Large_limited_0_at_model` has a member that `model_limited` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_Hahn2024Large_limited_0_at_model_inhabited : Prop :=
  ∃ alg : model_limited.Algo, ∃ w : model_limited.World, model_limited.admits alg w ∧ (fun w => (∀ i j, dist (w.1.2.start i) (w.1.2.start j) ≤ 1) ∧ MobilityMatters.Survey.PatternFormation.SymmetricityDivides w.1.2.start w.1.2.pattern ∧ MobilityMatters.Survey.PatternFormation.UnitDiscConnected w.1.2.pattern) w

/-- `obligation_optimal_colours_limited` at the variant's model `model_limited`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_limited_at_model : Prop :=
  obligation_optimal_colours_limited (M := model_limited) (hassumptions := model_limited_assumptions)
    (instances := fun w => (∀ i j, dist (w.1.2.start i) (w.1.2.start j) ≤ 1) ∧ MobilityMatters.Survey.PatternFormation.SymmetricityDivides w.1.2.start w.1.2.pattern ∧ MobilityMatters.Survey.PatternFormation.UnitDiscConnected w.1.2.pattern)

theorem obligation_optimal_colours_limited_at_model_iff : obligation_optimal_colours_limited_at_model ↔
    obligation_optimal_colours_limited (M := model_limited) (hassumptions := model_limited_assumptions)
    (instances := fun w => (∀ i j, dist (w.1.2.start i) (w.1.2.start j) ≤ 1) ∧ MobilityMatters.Survey.PatternFormation.SymmetricityDivides w.1.2.start w.1.2.pattern ∧ MobilityMatters.Survey.PatternFormation.UnitDiscConnected w.1.2.pattern) :=
  Iff.rfl

/-- The class of instances of `obligation_optimal_colours_limited_at_model` has a member that `model_limited` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_optimal_colours_limited_at_model_inhabited : Prop :=
  ∃ alg : model_limited.Algo, ∃ w : model_limited.World, model_limited.admits alg w ∧ (fun w => (∀ i j, dist (w.1.2.start i) (w.1.2.start j) ≤ 1) ∧ MobilityMatters.Survey.PatternFormation.SymmetricityDivides w.1.2.start w.1.2.pattern ∧ MobilityMatters.Survey.PatternFormation.UnitDiscConnected w.1.2.pattern) w

end Claims.pattern_formation
