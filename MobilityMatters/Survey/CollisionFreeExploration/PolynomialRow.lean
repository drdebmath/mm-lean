module

public import MobilityMatters.Survey.CollisionFreeExploration.PolynomialSchedule
public import MobilityMatters.Survey.CollisionFreeExploration.Labelled

@[expose] public section

/-! The labelled collision-free exploration row with the polynomial schedule. -/

namespace MobilityMatters.Survey.CollisionFreeExploration.PolynomialRow

open MobilityMatters.Formalization hiding Covers
open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.Flow
open MobilityMatters.Survey.CollisionFreeExploration.Labelled
open MobilityMatters.Survey.CollisionFreeExploration.PolynomialSchedule

/-- Labelled collision-free exploration in `O(n⁵ log n)` rounds. -/
theorem obligation_Czyzowicz2017Collisionfree_labelled_0 :
    Claims.collision_free_exploration.obligation_Czyzowicz2017Collisionfree_labelled_0
      model_labelled model_labelled_assumptions := by
  classical
  let alg : model_labelled.Algo := ⟨flowAlg polySched, flowAlg_admissible _ _⟩
  have key : ∀ w : model_labelled.World,
      Solves axes_labelled (flowAlg polySched) w.1 ∧
        StoppedBy axes_labelled (flowAlg polySched) w.1
          (startOf polySched (jf w.1.g.n + 1)) := by
    intro w
    have hw := w.2
    exact flow_solves flowAxes_labelled polySched polySched_ok w.1 hw
      (hw.2.2.2.2.2.1 rfl) (fun j => polySched_cov w.1.g hw.1 _)
  refine ⟨alg, 0, ⟨?_, trivial, trivial, ?_, ?_⟩⟩
  · exact ⟨⟨starInst 2, starInst_wf _ rfl (Or.inr rfl) 2 le_rfl⟩, trivial, trivial⟩
  · refine ⟨⟨2240, fun w _ => ?_⟩, fun w _ => ⟨_, settledBy_of_stoppedBy _ _ _ (key w).2⟩⟩
    have hn : 2 ≤ w.1.g.n := by
      have h := w.2.2.2.2.1
      exact h.1.trans h.2
    have hT := settledBy_of_stoppedBy axes_labelled _ _ (key w).2
    have h1 : time axes_labelled (flowAlg polySched) w.1 ≤
        startOf polySched (jf w.1.g.n + 1) := time_le_of_settledBy _ _ _ hT
    have h2 := polySched_time w.1.g.n hn
    show time axes_labelled (flowAlg polySched) w.1 ≤
      2240 * (w.1.g.n ^ 5 * Nat.log2 w.1.g.n) + 2240
    omega
  · exact fun w _ => (key w).1

end MobilityMatters.Survey.CollisionFreeExploration.PolynomialRow
