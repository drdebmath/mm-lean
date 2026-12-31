module

public import MobilityMatters.Survey.ObliviousExploration.Models.Assumptions.RingRandomizedSsync

@[expose] public section

/-!
# The rows of the variant `ring_randomized_ssync` of the family `oblivious-exploration`, bound to its model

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

/-- `obligation_Devismes2013Probabilistic_ring_randomized_ssync_0` at the variant's model `model_ring_randomized_ssync`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Devismes2013Probabilistic_ring_randomized_ssync_0_at_model : Prop :=
  obligation_Devismes2013Probabilistic_ring_randomized_ssync_0 (M := model_ring_randomized_ssync) (hassumptions := model_ring_randomized_ssync_assumptions)

theorem obligation_Devismes2013Probabilistic_ring_randomized_ssync_0_at_model_iff : obligation_Devismes2013Probabilistic_ring_randomized_ssync_0_at_model ↔
    obligation_Devismes2013Probabilistic_ring_randomized_ssync_0 (M := model_ring_randomized_ssync) (hassumptions := model_ring_randomized_ssync_assumptions) :=
  Iff.rfl

/-- `obligation_Devismes2010Small_ring_randomized_ssync_1` at the variant's model `model_ring_randomized_ssync`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Devismes2010Small_ring_randomized_ssync_1_at_model : Prop :=
  obligation_Devismes2010Small_ring_randomized_ssync_1 (M := model_ring_randomized_ssync) (hassumptions := model_ring_randomized_ssync_assumptions)

theorem obligation_Devismes2010Small_ring_randomized_ssync_1_at_model_iff : obligation_Devismes2010Small_ring_randomized_ssync_1_at_model ↔
    obligation_Devismes2010Small_ring_randomized_ssync_1 (M := model_ring_randomized_ssync) (hassumptions := model_ring_randomized_ssync_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Devismes2013Probabilistic_ring_randomized_ssync_0` at the variant's model `model_ring_randomized_ssync`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Devismes2013Probabilistic_ring_randomized_ssync_0_at_model : Prop :=
  obligation_lb_Devismes2013Probabilistic_ring_randomized_ssync_0 (M := model_ring_randomized_ssync) (hassumptions := model_ring_randomized_ssync_assumptions)

theorem obligation_lb_Devismes2013Probabilistic_ring_randomized_ssync_0_at_model_iff : obligation_lb_Devismes2013Probabilistic_ring_randomized_ssync_0_at_model ↔
    obligation_lb_Devismes2013Probabilistic_ring_randomized_ssync_0 (M := model_ring_randomized_ssync) (hassumptions := model_ring_randomized_ssync_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_agents_ring_randomized_ssync` at the variant's model `model_ring_randomized_ssync`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_agents_ring_randomized_ssync_at_model : Prop :=
  obligation_optimal_agents_ring_randomized_ssync (M := model_ring_randomized_ssync) (hassumptions := model_ring_randomized_ssync_assumptions)

theorem obligation_optimal_agents_ring_randomized_ssync_at_model_iff : obligation_optimal_agents_ring_randomized_ssync_at_model ↔
    obligation_optimal_agents_ring_randomized_ssync (M := model_ring_randomized_ssync) (hassumptions := model_ring_randomized_ssync_assumptions) :=
  Iff.rfl

end Claims.oblivious_exploration
