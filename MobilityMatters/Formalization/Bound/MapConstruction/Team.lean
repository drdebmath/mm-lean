module

public import MobilityMatters.Survey.MapConstruction.Model

@[expose] public section

/-!
# The rows of the variant `team` of the family `map-construction`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.map_construction

open MobilityMatters.Formalization
open MobilityMatters.Survey.MapConstruction

/-- `obligation_Das2007Map_team_0` at the reviewed model `(model_team_coprime .team)`: a proof counts for the row only with this statement (`accept.py`).  On the instances with gcd(n, k) = 1; the agents know k ([Das2007Map] p. 41). -/
def obligation_Das2007Map_team_0_at_model : Prop :=
  obligation_Das2007Map_team_0 (M := (model_team_coprime .team)) (hassumptions := (model_team_coprime_assumptions .team))

theorem obligation_Das2007Map_team_0_at_model_iff : obligation_Das2007Map_team_0_at_model ↔
    obligation_Das2007Map_team_0 (M := (model_team_coprime .team)) (hassumptions := (model_team_coprime_assumptions .team)) :=
  Iff.rfl

/-- `obligation_Das2007Map_team_1` at the reviewed model `(model_team_coprime .both)`: a proof counts for the row only with this statement (`accept.py`).  On the instances with gcd(n, k) = 1; the agents know n and k ([Das2007Map] Section 6, p. 45). -/
def obligation_Das2007Map_team_1_at_model : Prop :=
  obligation_Das2007Map_team_1 (M := (model_team_coprime .both)) (hassumptions := (model_team_coprime_assumptions .both))

theorem obligation_Das2007Map_team_1_at_model_iff : obligation_Das2007Map_team_1_at_model ↔
    obligation_Das2007Map_team_1 (M := (model_team_coprime .both)) (hassumptions := (model_team_coprime_assumptions .both)) :=
  Iff.rfl

/-- `obligation_lb_Das2007Map_team_0` at the variant's model `model_team`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Das2007Map_team_0_at_model : Prop :=
  obligation_lb_Das2007Map_team_0 (M := model_team) (hassumptions := model_team_assumptions)

theorem obligation_lb_Das2007Map_team_0_at_model_iff : obligation_lb_Das2007Map_team_0_at_model ↔
    obligation_lb_Das2007Map_team_0 (M := model_team) (hassumptions := model_team_assumptions) :=
  Iff.rfl

end Claims.map_construction
