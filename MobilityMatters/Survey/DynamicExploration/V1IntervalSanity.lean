module

public import MobilityMatters.Formalization.Bound.DynamicExploration.V1Interval

@[expose] public section

/-!
# Sanity facts of the 1-interval dynamic-exploration model (hub task 383)

`model_v_1_interval` is `composeUDynGoalC … (dynamicsReading .oneInterval) … DynGoal.exploration`
since the coordinator 2b of hub task 383.  The builder's sanity theorems `dynGoal_met` and
`dynGoal_not_all` (`Assemble/GraphAgents/DynamicGoal.lean`) take the variant's admission as a
hypothesis; here it is discharged for the generated parts: the idle program explores the one-node
instance, and does not explore the rooted two-node path (the run whose every round graph is the path).
Written by the #383 contributor (staged), added to the library at the coordinator 2b.
-/

namespace MobilityMatters.Survey.DynamicExploration.V1IntervalSanity

open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.DynamicExploration.Models

open MobilityMatters.Assemble.GraphAgents

private theorem oneNodeConnected : dynamicGoalOneNode.H.Connected := by
  change (⊥ : SimpleGraph (Fin 1)).Connected
  refine ⟨?_⟩
  intro u v
  rw [Subsingleton.elim u v]

private theorem worldAdmitted (w : GraphAgentInstance) (hG : w.H.Connected)
    (hL : ∀ i, w.labels i < w.team + w.labelBound) (hGood : w.goodCount = w.team)
    (hNode : w.labelsVisible = false) (hBound : w.labelBound = 0) :
    parts_v_1_interval.instanceOk axes_v_1_interval w := by
  refine ⟨w.hteam, trivial, hL, ⟨hGood ▸ w.hteam, hGood.le, fun _ => hGood⟩,
    trivial, hG, fun _ => hG, fun _ _ _ h => h.symm,
    w.hteam, ?_, hNode, LabelSpaceOk.of_zero _ _ hBound⟩
  change Countable (Fin w.n)
  infer_instance

theorem oneNodeAdmitted :
    parts_v_1_interval.instanceOk axes_v_1_interval dynamicGoalOneNode :=
  worldAdmitted _ oneNodeConnected (by decide) rfl rfl rfl

theorem stuckPathAdmitted :
    parts_v_1_interval.instanceOk axes_v_1_interval dynamicGoalStuckPath :=
  worldAdmitted _ ComposeFacts.twoPath_connected (by decide) rfl rfl rfl

theorem model_v_1_interval_met :
    ∃ u : model_v_1_interval.Algo, ∃ w : model_v_1_interval.World,
      model_v_1_interval.admits u w ∧ model_v_1_interval.Solves u w :=
  dynGoal_met axes_v_1_interval parts_v_1_interval rfl oneNodeAdmitted

theorem model_v_1_interval_not_all :
    ∃ u : model_v_1_interval.Algo, ∃ w : model_v_1_interval.World,
      model_v_1_interval.admits u w ∧ ¬ model_v_1_interval.Solves u w :=
  dynGoal_not_all axes_v_1_interval parts_v_1_interval rfl rfl stuckPathAdmitted

#print axioms model_v_1_interval_met
#print axioms model_v_1_interval_not_all

end MobilityMatters.Survey.DynamicExploration.V1IntervalSanity
