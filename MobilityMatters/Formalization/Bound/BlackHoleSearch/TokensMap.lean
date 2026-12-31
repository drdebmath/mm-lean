module

public import MobilityMatters.Survey.BlackHoleSearch.Models.Assumptions.TokensMap

@[expose] public section

/-!
# The rows of the variant `tokens_map` of the family `black-hole-search`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.black_hole_search

open MobilityMatters.Formalization
open MobilityMatters.Survey.BlackHoleSearch.Models

/-- `obligation_Flocchini2012PingPong_tokens_map_0` at the variant's model `model_tokens_map`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Flocchini2012PingPong_tokens_map_0_at_model : Prop :=
  obligation_Flocchini2012PingPong_tokens_map_0 (M := model_tokens_map) (hassumptions := model_tokens_map_assumptions)

theorem obligation_Flocchini2012PingPong_tokens_map_0_at_model_iff : obligation_Flocchini2012PingPong_tokens_map_0_at_model ↔
    obligation_Flocchini2012PingPong_tokens_map_0 (M := model_tokens_map) (hassumptions := model_tokens_map_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Dobrev2006Searching_tokens_map_0` at the variant's model `model_tokens_map`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Dobrev2006Searching_tokens_map_0_at_model : Prop :=
  obligation_lb_Dobrev2006Searching_tokens_map_0 (M := model_tokens_map) (hassumptions := model_tokens_map_assumptions)

theorem obligation_lb_Dobrev2006Searching_tokens_map_0_at_model_iff : obligation_lb_Dobrev2006Searching_tokens_map_0_at_model ↔
    obligation_lb_Dobrev2006Searching_tokens_map_0 (M := model_tokens_map) (hassumptions := model_tokens_map_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_agents_tokens_map` at the variant's model `model_tokens_map`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_agents_tokens_map_at_model : Prop :=
  obligation_optimal_agents_tokens_map (M := model_tokens_map) (hassumptions := model_tokens_map_assumptions)

theorem obligation_optimal_agents_tokens_map_at_model_iff : obligation_optimal_agents_tokens_map_at_model ↔
    obligation_optimal_agents_tokens_map (M := model_tokens_map) (hassumptions := model_tokens_map_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_time_tokens_map` at the variant's model `model_tokens_map`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_time_tokens_map_at_model : Prop :=
  obligation_optimal_time_tokens_map (M := model_tokens_map) (hassumptions := model_tokens_map_assumptions)

theorem obligation_optimal_time_tokens_map_at_model_iff : obligation_optimal_time_tokens_map_at_model ↔
    obligation_optimal_time_tokens_map (M := model_tokens_map) (hassumptions := model_tokens_map_assumptions) :=
  Iff.rfl

end Claims.black_hole_search
