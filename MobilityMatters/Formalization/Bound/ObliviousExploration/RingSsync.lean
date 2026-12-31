module

public import MobilityMatters.Survey.ObliviousExploration.Models.Assumptions.RingSsync

@[expose] public section

/-!
# The rows of the variant `ring_ssync` of the family `oblivious-exploration`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.oblivious_exploration

open MobilityMatters.Formalization
open MobilityMatters.Survey.ObliviousExploration.Models

/-- `obligation_Lamani2010Ring_ring_ssync_0` at the variant's model `model_ring_ssync`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Lamani2010Ring_ring_ssync_0_at_model : Prop :=
  obligation_Lamani2010Ring_ring_ssync_0 (M := model_ring_ssync) (hassumptions := model_ring_ssync_assumptions)

theorem obligation_Lamani2010Ring_ring_ssync_0_at_model_iff : obligation_Lamani2010Ring_ring_ssync_0_at_model ↔
    obligation_Lamani2010Ring_ring_ssync_0 (M := model_ring_ssync) (hassumptions := model_ring_ssync_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Devismes2013Probabilistic_ring_ssync_0` at the variant's model `model_ring_ssync`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Devismes2013Probabilistic_ring_ssync_0_at_model : Prop :=
  obligation_lb_Devismes2013Probabilistic_ring_ssync_0 (M := model_ring_ssync) (hassumptions := model_ring_ssync_assumptions)

theorem obligation_lb_Devismes2013Probabilistic_ring_ssync_0_at_model_iff : obligation_lb_Devismes2013Probabilistic_ring_ssync_0_at_model ↔
    obligation_lb_Devismes2013Probabilistic_ring_ssync_0 (M := model_ring_ssync) (hassumptions := model_ring_ssync_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Lamani2010Ring_ring_ssync_1` at the variant's model `model_ring_ssync`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Lamani2010Ring_ring_ssync_1_at_model : Prop :=
  obligation_lb_Lamani2010Ring_ring_ssync_1 (M := model_ring_ssync) (hassumptions := model_ring_ssync_assumptions)

theorem obligation_lb_Lamani2010Ring_ring_ssync_1_at_model_iff : obligation_lb_Lamani2010Ring_ring_ssync_1_at_model ↔
    obligation_lb_Lamani2010Ring_ring_ssync_1 (M := model_ring_ssync) (hassumptions := model_ring_ssync_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Flocchini2013Ring_ring_ssync_2` at the variant's model `model_ring_ssync`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Flocchini2013Ring_ring_ssync_2_at_model : Prop :=
  obligation_lb_Flocchini2013Ring_ring_ssync_2 (M := model_ring_ssync) (hassumptions := model_ring_ssync_assumptions)

theorem obligation_lb_Flocchini2013Ring_ring_ssync_2_at_model_iff : obligation_lb_Flocchini2013Ring_ring_ssync_2_at_model ↔
    obligation_lb_Flocchini2013Ring_ring_ssync_2 (M := model_ring_ssync) (hassumptions := model_ring_ssync_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Flocchini2013Ring_ring_ssync_3` at the variant's model `model_ring_ssync`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Flocchini2013Ring_ring_ssync_3_at_model : Prop :=
  obligation_lb_Flocchini2013Ring_ring_ssync_3 (M := model_ring_ssync) (hassumptions := model_ring_ssync_assumptions)

theorem obligation_lb_Flocchini2013Ring_ring_ssync_3_at_model_iff : obligation_lb_Flocchini2013Ring_ring_ssync_3_at_model ↔
    obligation_lb_Flocchini2013Ring_ring_ssync_3 (M := model_ring_ssync) (hassumptions := model_ring_ssync_assumptions) :=
  Iff.rfl

/-- `open_ring_ssync_oblivious_exploration_0` at the variant's model `model_ring_ssync`: a proof counts for the row only with this statement (`accept.py`). -/
def open_ring_ssync_oblivious_exploration_0_at_model : Prop :=
  open_ring_ssync_oblivious_exploration_0 (M := model_ring_ssync) (hassumptions := model_ring_ssync_assumptions)

theorem open_ring_ssync_oblivious_exploration_0_at_model_iff : open_ring_ssync_oblivious_exploration_0_at_model ↔
    open_ring_ssync_oblivious_exploration_0 (M := model_ring_ssync) (hassumptions := model_ring_ssync_assumptions) :=
  Iff.rfl

end Claims.oblivious_exploration
