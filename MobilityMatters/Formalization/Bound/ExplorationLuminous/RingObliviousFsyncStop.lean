module

public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.RingObliviousFsyncStop

@[expose] public section

/-!
# The rows of the variant `ring_oblivious_fsync_stop` of the family `exploration-luminous`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.exploration_luminous

open MobilityMatters.Formalization
open MobilityMatters.Survey.ExplorationLuminous.Models

/-- `obligation_Datta2013Local_ring_oblivious_fsync_stop_0` at the variant's model `model_ring_oblivious_fsync_stop`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Datta2013Local_ring_oblivious_fsync_stop_0_at_model : Prop :=
  obligation_Datta2013Local_ring_oblivious_fsync_stop_0 (M := model_ring_oblivious_fsync_stop) (hassumptions := model_ring_oblivious_fsync_stop_assumptions)
    (programs := fun a => MobilityMatters.Assemble.LuminousRing.TowerlessStart a.1)

theorem obligation_Datta2013Local_ring_oblivious_fsync_stop_0_at_model_iff : obligation_Datta2013Local_ring_oblivious_fsync_stop_0_at_model ↔
    obligation_Datta2013Local_ring_oblivious_fsync_stop_0 (M := model_ring_oblivious_fsync_stop) (hassumptions := model_ring_oblivious_fsync_stop_assumptions)
    (programs := fun a => MobilityMatters.Assemble.LuminousRing.TowerlessStart a.1) :=
  Iff.rfl

/-- The class of programs of `obligation_Datta2013Local_ring_oblivious_fsync_stop_0_at_model` has a solver in `model_ring_oblivious_fsync_stop` (`Model.ProgramsMet`). -/
def obligation_Datta2013Local_ring_oblivious_fsync_stop_0_at_model_programs_met : Prop :=
  Model.ProgramsMet model_ring_oblivious_fsync_stop (fun a => MobilityMatters.Assemble.LuminousRing.TowerlessStart a.1)

/-- `obligation_lb_Datta2013Local_ring_oblivious_fsync_stop_0` at the variant's model `model_ring_oblivious_fsync_stop`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Datta2013Local_ring_oblivious_fsync_stop_0_at_model : Prop :=
  obligation_lb_Datta2013Local_ring_oblivious_fsync_stop_0 (M := model_ring_oblivious_fsync_stop) (hassumptions := model_ring_oblivious_fsync_stop_assumptions)
    (programs := fun a => MobilityMatters.Assemble.LuminousRing.TowerlessStart a.1)

theorem obligation_lb_Datta2013Local_ring_oblivious_fsync_stop_0_at_model_iff : obligation_lb_Datta2013Local_ring_oblivious_fsync_stop_0_at_model ↔
    obligation_lb_Datta2013Local_ring_oblivious_fsync_stop_0 (M := model_ring_oblivious_fsync_stop) (hassumptions := model_ring_oblivious_fsync_stop_assumptions)
    (programs := fun a => MobilityMatters.Assemble.LuminousRing.TowerlessStart a.1) :=
  Iff.rfl

/-- The class of programs of `obligation_lb_Datta2013Local_ring_oblivious_fsync_stop_0_at_model` has a solver in `model_ring_oblivious_fsync_stop` (`Model.ProgramsMet`). -/
def obligation_lb_Datta2013Local_ring_oblivious_fsync_stop_0_at_model_programs_met : Prop :=
  Model.ProgramsMet model_ring_oblivious_fsync_stop (fun a => MobilityMatters.Assemble.LuminousRing.TowerlessStart a.1)

/-- `obligation_optimal_agents_ring_oblivious_fsync_stop` at the variant's model `model_ring_oblivious_fsync_stop`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_agents_ring_oblivious_fsync_stop_at_model : Prop :=
  obligation_optimal_agents_ring_oblivious_fsync_stop (M := model_ring_oblivious_fsync_stop) (hassumptions := model_ring_oblivious_fsync_stop_assumptions)
    (programs := fun a => MobilityMatters.Assemble.LuminousRing.TowerlessStart a.1)

theorem obligation_optimal_agents_ring_oblivious_fsync_stop_at_model_iff : obligation_optimal_agents_ring_oblivious_fsync_stop_at_model ↔
    obligation_optimal_agents_ring_oblivious_fsync_stop (M := model_ring_oblivious_fsync_stop) (hassumptions := model_ring_oblivious_fsync_stop_assumptions)
    (programs := fun a => MobilityMatters.Assemble.LuminousRing.TowerlessStart a.1) :=
  Iff.rfl

/-- The class of programs of `obligation_optimal_agents_ring_oblivious_fsync_stop_at_model` has a solver in `model_ring_oblivious_fsync_stop` (`Model.ProgramsMet`). -/
def obligation_optimal_agents_ring_oblivious_fsync_stop_at_model_programs_met : Prop :=
  Model.ProgramsMet model_ring_oblivious_fsync_stop (fun a => MobilityMatters.Assemble.LuminousRing.TowerlessStart a.1)

/-- `obligation_optimal_colours_ring_oblivious_fsync_stop` at the variant's model `model_ring_oblivious_fsync_stop`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_ring_oblivious_fsync_stop_at_model : Prop :=
  obligation_optimal_colours_ring_oblivious_fsync_stop (M := model_ring_oblivious_fsync_stop) (hassumptions := model_ring_oblivious_fsync_stop_assumptions)

theorem obligation_optimal_colours_ring_oblivious_fsync_stop_at_model_iff : obligation_optimal_colours_ring_oblivious_fsync_stop_at_model ↔
    obligation_optimal_colours_ring_oblivious_fsync_stop (M := model_ring_oblivious_fsync_stop) (hassumptions := model_ring_oblivious_fsync_stop_assumptions) :=
  Iff.rfl

end Claims.exploration_luminous
