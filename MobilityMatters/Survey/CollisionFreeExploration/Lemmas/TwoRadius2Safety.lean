module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2Algo
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2Joint
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2PreJoint

@[expose] public section

/-!
# Collision-free exploration with vision of radius 2: no collision (hub task 495)

The run is cut at the first round in which both agents start the synchronised phase
(`TwoRadius2Run.JointStart`): before it `TwoRadius2PreJoint.r2_noCollision_preJoint` (exploration,
wait and handshake), from it on `TwoRadius2Joint.r2_noCollision_joint` ([Papin2026Deterministic]
Alg. 2). The combination below is proved; the two parts are subtasks of hub task 536 (541, 542,
with the run lemmas in 540).

| source | Lean name | status |
|---|---|---|
| [Papin2026Deterministic] §7 (safety), for the algorithm `TwoRadius2Algo.r2Algo` | `r2_noCollision` | PROVED (via subtasks 540-542 of hub task 536, all sorry-free; standard axioms) |
| the cut at the first `JointStart` | `noCollision_st` | PROVED (from the subtask lemmas) |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Safety

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo

open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Run in
/-- The first `JointStart` splits the run: before it `r2_noCollision_preJoint`, from it on
`r2_noCollision_joint`. -/
theorem noCollision_st (w : CFInstance) (hw : WellFormed axes_two_radius_2 w) (t : ℕ)
    (i j : Fin w.k) (hij : i ≠ j) : (st w t i).pos ≠ (st w t j).pos := by
  classical
  by_cases hex : ∃ t', t' < t ∧ JointStart w t'
  · have hE : ∃ t', JointStart w t' := ⟨hex.choose, hex.choose_spec.2⟩
    have h0 : JointStart w (Nat.find hE) := Nat.find_spec hE
    have hmin : ∀ t' < Nat.find hE, ¬ JointStart w t' := fun t' ht' => Nat.find_min hE ht'
    have hle : Nat.find hE ≤ t := le_of_lt (lt_of_le_of_lt (Nat.find_min' hE hex.choose_spec.2)
      hex.choose_spec.1)
    exact TwoRadius2Joint.r2_noCollision_joint w hw _ h0
      (TwoRadius2PreJoint.r2_noCollision_preJoint w hw _ hmin) t hle i j hij
  · exact TwoRadius2PreJoint.r2_noCollision_preJoint w hw t
      (fun t' ht' h => hex ⟨t', ht', h⟩) i j hij

/-- **No collision**: the two agents are never on one node. -/
theorem r2_noCollision (w : CFInstance) (hw : WellFormed axes_two_radius_2 w) :
    NoCollision axes_two_radius_2 r2Algo w := by
  intro t i j hij
  exact noCollision_st w hw t i j hij

end MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Safety
