module

public import MobilityMatters.Survey.ExplorationLuminous.GridTwoChiralityRotate
public import MobilityMatters.Survey.ExplorationLuminous.GridStopOneRobot

@[expose] public section

/-! The two requested generated chirality-grid row terms.
The upper bound uses the two-robot, three-colour solver; optimality also uses the
existing same-model one-robot impossibility. -/

namespace MobilityMatters.Survey.ExplorationLuminous.GridTwoChiralityRows
open MobilityMatters.Formalization
open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Survey.ExplorationLuminous.GridTwoChirality
open MobilityMatters.Survey.ExplorationLuminous.GridTwoChiralityRotate
open MobilityMatters.Survey.ExplorationLuminous.GridStopOneRobot.Chirality
open MobilityMatters.Assemble.LuminousGrid (GridAlgo)

theorem obligation_Nagahama2022Grid_grid_fsync_stop_chirality_0 :
    Claims.exploration_luminous.obligation_Nagahama2022Grid_grid_fsync_stop_chirality_0
      model_grid_fsync_stop_chirality model_grid_fsync_stop_chirality_assumptions := by
  refine ⟨algorithm, fun _ => le_rfl, fun _ => le_rfl, trivial, trivial,
    ⟨⟨(2,3), Or.inl ⟨le_rfl, le_rfl⟩⟩, trivial⟩, ?_⟩
  intro w _
  exact all_solves w.1.1 w.1.2 w.2

theorem obligation_optimal_agents_grid_fsync_stop_chirality :
    Claims.exploration_luminous.obligation_optimal_agents_grid_fsync_stop_chirality
      model_grid_fsync_stop_chirality model_grid_fsync_stop_chirality_assumptions := by
  refine ⟨⟨algorithm, le_rfl, ⟨⟨(2,3), Or.inl ⟨le_rfl, le_rfl⟩⟩, trivial⟩,
    fun w _ => all_solves w.1.1 w.1.2 w.2⟩, ?_⟩
  intro alg hall
  by_contra h
  change ¬ 2 ≤ (alg : GridAlgo).robots at h
  have h1 : (alg : GridAlgo).robots ≤ 1 := by omega
  exact one_robot_not_stop_C alg h1 (hall w44 trivial)

end MobilityMatters.Survey.ExplorationLuminous.GridTwoChiralityRows
