module

public import MobilityMatters.Survey.ExplorationLuminous.GridNagahamaRun
public import MobilityMatters.Survey.ExplorationLuminous.GridOneRobotCore

@[expose] public section

/-!
# One robot cannot explore a grid (12 Nov 2026)

[Bramas2023Chirality] (the two-robot bound for perpetual exploration, "the one-robot bound also
holds for terminating exploration [Nagahama2022Grid]"): a robot far from the walls sees nothing
but itself, and the adversary sets its frame so that it moves between two nodes.

Here the argument is made in the egocentric grid engine (`Assemble/GridEgo.lean`), for
`1 ≤ φ ≤ 2`, with the adversary using **rotations only** (so it holds with and without a common
chirality), for any number of colours and states, and any designated start:

* **Complete nodes** (`Complete`): every point within Manhattan distance `φ` of the node is a
  node of the grid.  There the view of a lone robot is the same in every frame (`look_frozen`).
* **The bouncing run** (`bounce`): when the lone robot stands on a complete node and steps, the
  adversary picks the rotation that sends it back to the node it came from (at the start, to
  its eastern neighbour).  A *deep* node (complete, with complete neighbours) can then be entered
  only from a complete node, hence only by going back: the robot visits at most two deep nodes,
  and the grid `9 × 9` has three.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridOneRobot

open MobilityMatters.Graphs MobilityMatters.Common
open MobilityMatters.Assemble.GraphRobots MobilityMatters.Assemble.GridEgo
open MobilityMatters.Survey.ExplorationLuminous.GridNagahama


/-- **No program of at most one robot meets the terminating goal on the grid `9 × 9`.**  Over
the meanings of the assumptions; the old statement is derived in
`Assemble/GraphRobots/SplitCheckProofs.lean`. -/
theorem not_task_one (P : Assumptions.Model.Topology.GridEgo.Parts)
    (hst : P.start = Assumptions.Engine.Start.Designated.meaning)
    (hf : P.faults = Assumptions.Model.Faults.None.meaning)
    (hs : P.scheduler = Assumptions.Family.Scheduler.FSync.meaning)
    (hex : P.exclusivity.AdmitsSolo)
    (hgl : P.goal = Assumptions.Family.Goal.ExplorationLuminous.Terminating.meaning)
    (hφ1 : 1 ≤ P.visibility.range) (hφ : P.visibility.range ≤ 2)
    (alg : EgoAlgorithm) (hk : alg.team ≤ 1) :
    ¬ Assumptions.Model.Topology.GridEgo.task P alg grid9 := by
  intro hT
  obtain ⟨e, h0, henv, hrun, -, D, hD⟩ := not_explores_one P hst hf hs hex hφ1 hφ alg hk
  have hg := hT e h0 henv hrun
  rw [hgl] at hg
  obtain ⟨t, r, hr⟩ := hg.1 D
  exact hD t r hr

/-! ## F. The rows

`QuestionOn` with the class of all instances; the class is inhabited (every program of one robot
admits every grid: the start is designated).  The model with chirality and `φ = 2` has a solver,
Algorithm 1 of [Nagahama2022Grid] (`GridNagahama.n_solves`), so the row counts. -/

open MobilityMatters.Formalization in
/-- **[Bramas2023Chirality], the one-robot bound, chirality and `φ = 2`, terminating**: no
algorithm of one robot explores every grid.  Non-vacuity: `GridNagahama.n_solves`, a two-robot,
two-colour, one-state solver in the same model. -/
theorem lb_Bramas2023Chirality_grid_fsync_stop_chirality_phi2_0 :
    Claims.exploration_luminous.obligation_lb_Bramas2023Chirality_grid_fsync_stop_chirality_phi2_0
      Models.model_grid_fsync_stop_chirality_phi2
      Models.model_grid_fsync_stop_chirality_phi2_assumptions := by
  rintro ⟨alg, ha, -, -, -, -, hall⟩
  have hk : alg.1.team ≤ 1 := ha grid9
  exact not_task_one Models.parts_grid_fsync_stop_chirality_phi2 rfl rfl rfl
    Assumptions.Engine.Exclusivity.Towers.admitsSolo rfl (by decide) (by decide) alg.1 hk (hall grid9 (And.intro trivial trivial) trivial)

open MobilityMatters.Formalization in
/-- **The agent optimality, chirality and `φ = 2`, terminating**: two robots with two colours
and no other memory explore every grid and stop (`GridNagahama.n_solves`), and no algorithm of
one robot does (`not_task_one`). -/
theorem optimal_agents_grid_fsync_stop_chirality_phi2 :
    Claims.exploration_luminous.obligation_optimal_agents_grid_fsync_stop_chirality_phi2
      Models.model_grid_fsync_stop_chirality_phi2
      Models.model_grid_fsync_stop_chirality_phi2_assumptions := by
  refine ⟨⟨⟨nAlg, nAlg_admissible⟩, le_rfl, ⟨grid1, And.intro trivial trivial⟩, fun w _ => n_solves w⟩, ?_⟩
  intro alg hall
  by_contra hlt
  have hk : alg.1.team ≤ 1 := by
    have : Models.model_grid_fsync_stop_chirality_phi2.agents alg < 2 := by omega
    exact Nat.lt_succ_iff.mp this
  exact not_task_one Models.parts_grid_fsync_stop_chirality_phi2 rfl rfl rfl
    Assumptions.Engine.Exclusivity.Towers.admitsSolo rfl (by decide) (by decide) alg.1 hk (hall grid9 (And.intro trivial trivial))

end MobilityMatters.Survey.ExplorationLuminous.GridOneRobot

#print axioms MobilityMatters.Survey.ExplorationLuminous.GridOneRobot.lb_Bramas2023Chirality_grid_fsync_stop_chirality_phi2_0
#print axioms MobilityMatters.Survey.ExplorationLuminous.GridOneRobot.optimal_agents_grid_fsync_stop_chirality_phi2
