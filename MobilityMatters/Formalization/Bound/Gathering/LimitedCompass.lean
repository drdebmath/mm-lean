module

public import MobilityMatters.Survey.Gathering.Models.Assumptions.LimitedCompass
public import MobilityMatters.Survey.Gathering.LimitedCompassNonRigid

@[expose] public section

/-!
# The rows of the variant `limited_compass` of the family `gathering`, bound to its model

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

/-- `obligation_Flocchini2005Limited_limited_compass_0` at the reviewed model `MobilityMatters.Survey.Gathering.LimitedCompassNonRigid.model_limited_compass_nonrigid`: a proof counts for the row only with this statement (`accept.py`).  One program for every minimum distance `δ > 0` of a move, which the robots do not know ([Flocchini2005Limited] Assumption A1, p. 152). -/
def obligation_Flocchini2005Limited_limited_compass_0_at_model : Prop :=
  obligation_Flocchini2005Limited_limited_compass_0 (M := MobilityMatters.Survey.Gathering.LimitedCompassNonRigid.model_limited_compass_nonrigid) (hassumptions := MobilityMatters.Survey.Gathering.LimitedCompassNonRigid.model_limited_compass_nonrigid_assumptions)

theorem obligation_Flocchini2005Limited_limited_compass_0_at_model_iff : obligation_Flocchini2005Limited_limited_compass_0_at_model ↔
    obligation_Flocchini2005Limited_limited_compass_0 (M := MobilityMatters.Survey.Gathering.LimitedCompassNonRigid.model_limited_compass_nonrigid) (hassumptions := MobilityMatters.Survey.Gathering.LimitedCompassNonRigid.model_limited_compass_nonrigid_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Flocchini2005Limited_limited_compass_0` at the variant's model `model_limited_compass`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Flocchini2005Limited_limited_compass_0_at_model : Prop :=
  obligation_lb_Flocchini2005Limited_limited_compass_0 (M := model_limited_compass) (hassumptions := model_limited_compass_assumptions)

theorem obligation_lb_Flocchini2005Limited_limited_compass_0_at_model_iff : obligation_lb_Flocchini2005Limited_limited_compass_0_at_model ↔
    obligation_lb_Flocchini2005Limited_limited_compass_0 (M := model_limited_compass) (hassumptions := model_limited_compass_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_colours_limited_compass` at the reviewed model `MobilityMatters.Survey.Gathering.LimitedCompassNonRigid.model_limited_compass_nonrigid`: a proof counts for the row only with this statement (`accept.py`).  One program for every minimum distance `δ > 0` of a move, which the robots do not know ([Flocchini2005Limited] Assumption A1, p. 152). -/
def obligation_optimal_colours_limited_compass_at_model : Prop :=
  obligation_optimal_colours_limited_compass (M := MobilityMatters.Survey.Gathering.LimitedCompassNonRigid.model_limited_compass_nonrigid) (hassumptions := MobilityMatters.Survey.Gathering.LimitedCompassNonRigid.model_limited_compass_nonrigid_assumptions)

theorem obligation_optimal_colours_limited_compass_at_model_iff : obligation_optimal_colours_limited_compass_at_model ↔
    obligation_optimal_colours_limited_compass (M := MobilityMatters.Survey.Gathering.LimitedCompassNonRigid.model_limited_compass_nonrigid) (hassumptions := MobilityMatters.Survey.Gathering.LimitedCompassNonRigid.model_limited_compass_nonrigid_assumptions) :=
  Iff.rfl

end Claims.gathering
