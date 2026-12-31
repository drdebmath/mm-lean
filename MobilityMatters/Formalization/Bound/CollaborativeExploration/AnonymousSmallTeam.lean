module

public import MobilityMatters.Survey.CollaborativeExploration.Models.Assumptions.AnonymousSmallTeam

@[expose] public section

/-!
# The rows of the variant `anonymous_small_team` of the family `collaborative-exploration`, bound to its model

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

/-- `obligation_lb_Disser2019Pebbles_anonymous_small_team_0` at the variant's model `model_anonymous_small_team`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Disser2019Pebbles_anonymous_small_team_0_at_model : Prop :=
  obligation_lb_Disser2019Pebbles_anonymous_small_team_0 (M := model_anonymous_small_team) (hassumptions := model_anonymous_small_team_assumptions)

theorem obligation_lb_Disser2019Pebbles_anonymous_small_team_0_at_model_iff : obligation_lb_Disser2019Pebbles_anonymous_small_team_0_at_model ↔
    obligation_lb_Disser2019Pebbles_anonymous_small_team_0 (M := model_anonymous_small_team) (hassumptions := model_anonymous_small_team_assumptions) :=
  Iff.rfl

end Claims.collaborative_exploration
