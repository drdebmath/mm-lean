module

public import MobilityMatters.Survey.ObliviousExploration.Models.Assumptions.RingExclusivePerpetual
public import MobilityMatters.Survey.ObliviousExploration.RingThreeAsync

@[expose] public section

/-!
# The rows of the variant `ring_exclusive_perpetual` of the family `oblivious-exploration`, bound to its model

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

/-- `obligation_Blin2010Exclusive_ring_exclusive_perpetual_0` at the reviewed model `MobilityMatters.Survey.ObliviousExploration.RingThreeAsync.model_ring_exclusive_perpetual_async`: a proof counts for the row only with this statement (`accept.py`).  Read on full ASYNC runs, in which a robot may move by an outdated view ([Berard2016Formal] 3.1; [Blin2010Exclusive] Section 2). -/
def obligation_Blin2010Exclusive_ring_exclusive_perpetual_0_at_model : Prop :=
  obligation_Blin2010Exclusive_ring_exclusive_perpetual_0 (M := MobilityMatters.Survey.ObliviousExploration.RingThreeAsync.model_ring_exclusive_perpetual_async) (hassumptions := (MobilityMatters.Survey.ObliviousExploration.RingThreeAsync.asyncModel_assumptions .strong))

theorem obligation_Blin2010Exclusive_ring_exclusive_perpetual_0_at_model_iff : obligation_Blin2010Exclusive_ring_exclusive_perpetual_0_at_model ↔
    obligation_Blin2010Exclusive_ring_exclusive_perpetual_0 (M := MobilityMatters.Survey.ObliviousExploration.RingThreeAsync.model_ring_exclusive_perpetual_async) (hassumptions := (MobilityMatters.Survey.ObliviousExploration.RingThreeAsync.asyncModel_assumptions .strong)) :=
  Iff.rfl

/-- `obligation_Berard2016Formal_ring_exclusive_perpetual_1` at the reviewed model `MobilityMatters.Survey.ObliviousExploration.RingThreeAsync.model_ring_exclusive_perpetual_async`: a proof counts for the row only with this statement (`accept.py`).  Read on full ASYNC runs, in which a robot may move by an outdated view ([Berard2016Formal] 3.1; [Blin2010Exclusive] Section 2). -/
def obligation_Berard2016Formal_ring_exclusive_perpetual_1_at_model : Prop :=
  obligation_Berard2016Formal_ring_exclusive_perpetual_1 (M := MobilityMatters.Survey.ObliviousExploration.RingThreeAsync.model_ring_exclusive_perpetual_async) (hassumptions := (MobilityMatters.Survey.ObliviousExploration.RingThreeAsync.asyncModel_assumptions .strong))

theorem obligation_Berard2016Formal_ring_exclusive_perpetual_1_at_model_iff : obligation_Berard2016Formal_ring_exclusive_perpetual_1_at_model ↔
    obligation_Berard2016Formal_ring_exclusive_perpetual_1 (M := MobilityMatters.Survey.ObliviousExploration.RingThreeAsync.model_ring_exclusive_perpetual_async) (hassumptions := (MobilityMatters.Survey.ObliviousExploration.RingThreeAsync.asyncModel_assumptions .strong)) :=
  Iff.rfl

/-- `obligation_DAngelo2015Unified_ring_exclusive_perpetual_2` at the variant's model `model_ring_exclusive_perpetual`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_DAngelo2015Unified_ring_exclusive_perpetual_2_at_model : Prop :=
  obligation_DAngelo2015Unified_ring_exclusive_perpetual_2 (M := model_ring_exclusive_perpetual) (hassumptions := model_ring_exclusive_perpetual_assumptions)

theorem obligation_DAngelo2015Unified_ring_exclusive_perpetual_2_at_model_iff : obligation_DAngelo2015Unified_ring_exclusive_perpetual_2_at_model ↔
    obligation_DAngelo2015Unified_ring_exclusive_perpetual_2 (M := model_ring_exclusive_perpetual) (hassumptions := model_ring_exclusive_perpetual_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Blin2010Exclusive_ring_exclusive_perpetual_0` at the variant's model `model_ring_exclusive_perpetual`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Blin2010Exclusive_ring_exclusive_perpetual_0_at_model : Prop :=
  obligation_lb_Blin2010Exclusive_ring_exclusive_perpetual_0 (M := model_ring_exclusive_perpetual) (hassumptions := model_ring_exclusive_perpetual_assumptions)

theorem obligation_lb_Blin2010Exclusive_ring_exclusive_perpetual_0_at_model_iff : obligation_lb_Blin2010Exclusive_ring_exclusive_perpetual_0_at_model ↔
    obligation_lb_Blin2010Exclusive_ring_exclusive_perpetual_0 (M := model_ring_exclusive_perpetual) (hassumptions := model_ring_exclusive_perpetual_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Blin2010Exclusive_ring_exclusive_perpetual_1` at the variant's model `model_ring_exclusive_perpetual`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Blin2010Exclusive_ring_exclusive_perpetual_1_at_model : Prop :=
  obligation_lb_Blin2010Exclusive_ring_exclusive_perpetual_1 (M := model_ring_exclusive_perpetual) (hassumptions := model_ring_exclusive_perpetual_assumptions)

theorem obligation_lb_Blin2010Exclusive_ring_exclusive_perpetual_1_at_model_iff : obligation_lb_Blin2010Exclusive_ring_exclusive_perpetual_1_at_model ↔
    obligation_lb_Blin2010Exclusive_ring_exclusive_perpetual_1 (M := model_ring_exclusive_perpetual) (hassumptions := model_ring_exclusive_perpetual_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Ilcinkas2019Exploration_ring_exclusive_perpetual_2` at the variant's model `model_ring_exclusive_perpetual`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Ilcinkas2019Exploration_ring_exclusive_perpetual_2_at_model : Prop :=
  obligation_lb_Ilcinkas2019Exploration_ring_exclusive_perpetual_2 (M := model_ring_exclusive_perpetual) (hassumptions := model_ring_exclusive_perpetual_assumptions)

theorem obligation_lb_Ilcinkas2019Exploration_ring_exclusive_perpetual_2_at_model_iff : obligation_lb_Ilcinkas2019Exploration_ring_exclusive_perpetual_2_at_model ↔
    obligation_lb_Ilcinkas2019Exploration_ring_exclusive_perpetual_2 (M := model_ring_exclusive_perpetual) (hassumptions := model_ring_exclusive_perpetual_assumptions) :=
  Iff.rfl

/-- `open_ring_exclusive_perpetual_oblivious_exploration_0` at the variant's model `model_ring_exclusive_perpetual`: a proof counts for the row only with this statement (`accept.py`). -/
def open_ring_exclusive_perpetual_oblivious_exploration_0_at_model : Prop :=
  open_ring_exclusive_perpetual_oblivious_exploration_0 (M := model_ring_exclusive_perpetual) (hassumptions := model_ring_exclusive_perpetual_assumptions)

theorem open_ring_exclusive_perpetual_oblivious_exploration_0_at_model_iff : open_ring_exclusive_perpetual_oblivious_exploration_0_at_model ↔
    open_ring_exclusive_perpetual_oblivious_exploration_0 (M := model_ring_exclusive_perpetual) (hassumptions := model_ring_exclusive_perpetual_assumptions) :=
  Iff.rfl

end Claims.oblivious_exploration
