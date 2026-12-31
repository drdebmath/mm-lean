module

public import MobilityMatters.Survey.Exploration.Models.Assumptions.KnownN

@[expose] public section

/-!
# The rows of the variant `known_n` of the family `exploration`, bound to its model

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

/-- `obligation_Reingold2008Undirected_known_n_0` at the variant's model `model_known_n`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Reingold2008Undirected_known_n_0_at_model : Prop :=
  obligation_Reingold2008Undirected_known_n_0 (M := model_known_n) (hassumptions := model_known_n_assumptions)

theorem obligation_Reingold2008Undirected_known_n_0_at_model_iff : obligation_Reingold2008Undirected_known_n_0_at_model ↔
    obligation_Reingold2008Undirected_known_n_0 (M := model_known_n) (hassumptions := model_known_n_assumptions) :=
  Iff.rfl

/-- `obligation_Pattanayak2026Rendezvous_known_n_1` at the variant's model `model_known_n`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Pattanayak2026Rendezvous_known_n_1_at_model : Prop :=
  obligation_Pattanayak2026Rendezvous_known_n_1 (M := model_known_n) (hassumptions := model_known_n_assumptions)

theorem obligation_Pattanayak2026Rendezvous_known_n_1_at_model_iff : obligation_Pattanayak2026Rendezvous_known_n_1_at_model ↔
    obligation_Pattanayak2026Rendezvous_known_n_1 (M := model_known_n) (hassumptions := model_known_n_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Disser2019Pebbles_known_n_0` at the variant's model `model_known_n`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Disser2019Pebbles_known_n_0_at_model : Prop :=
  obligation_lb_Disser2019Pebbles_known_n_0 (M := model_known_n) (hassumptions := model_known_n_assumptions)

theorem obligation_lb_Disser2019Pebbles_known_n_0_at_model_iff : obligation_lb_Disser2019Pebbles_known_n_0_at_model ↔
    obligation_lb_Disser2019Pebbles_known_n_0 (M := model_known_n) (hassumptions := model_known_n_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Pattanayak2026Rendezvous_known_n_1` at the variant's model `model_known_n`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Pattanayak2026Rendezvous_known_n_1_at_model : Prop :=
  obligation_lb_Pattanayak2026Rendezvous_known_n_1 (M := model_known_n) (hassumptions := model_known_n_assumptions)

theorem obligation_lb_Pattanayak2026Rendezvous_known_n_1_at_model_iff : obligation_lb_Pattanayak2026Rendezvous_known_n_1_at_model ↔
    obligation_lb_Pattanayak2026Rendezvous_known_n_1 (M := model_known_n) (hassumptions := model_known_n_assumptions) :=
  Iff.rfl

/-- `open_known_n_exploration_0` at the variant's model `model_known_n`: a proof counts for the row only with this statement (`accept.py`). -/
def open_known_n_exploration_0_at_model : Prop :=
  open_known_n_exploration_0 (M := model_known_n) (hassumptions := model_known_n_assumptions)

theorem open_known_n_exploration_0_at_model_iff : open_known_n_exploration_0_at_model ↔
    open_known_n_exploration_0 (M := model_known_n) (hassumptions := model_known_n_assumptions) :=
  Iff.rfl

end Claims.exploration
