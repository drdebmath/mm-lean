module

public import MobilityMatters.Survey.ExplorationLuminous.Models.GridFsyncPerpetual
public import MobilityMatters.Survey.ExplorationLuminous.GridOneRobotCore

@[expose] public section

/-!
# One robot (or none) cannot explore a grid perpetually (hub task #154, subtask)

In the generated model `grid-fsync-perpetual` (FSYNC, `φ = 1`, no chirality: the adversary picks
any of the eight frames for every robot in every round; designated start), every program of at
most one robot fails on some grid with at least five rows and five columns: in some admitted run
from the designated start some node is empty from some round on.

Proof (hub task #2519): the bouncing run of [Bramas2023Chirality] Theorem 1, already proved over
the meanings of the assumptions as `GridOneRobot.not_explores_one` (`GridOneRobotCore.lean`), on
the grid `9 × 9`: on a complete node the view of a lone robot is the same in every frame, and when
it steps the adversary picks the rotation sending it back where it came from, so it visits at most
two of three deep nodes and some node is empty in every round (here from round `0` on).  The
adversary uses rotations only, which the model without chirality admits; towers admit the runs of
a single robot.  Team 0: every node is empty.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridSmallTeamFails

open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Assemble.GridEgo
open MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.GridEgo

/-- **At most one robot fails**: for every program of at most one robot there are a grid with
at least five rows and five columns and an admitted run of `grid-fsync-perpetual` from the
designated start in which some node is empty from some round on. -/
theorem small_team_fails (alg : EgoAlgorithm) (h1 : alg.team ≤ 1) :
    ∃ w : GridRobotInstance, 5 ≤ w.a ∧ 5 ≤ w.b ∧
      ∃ e : EgoProgram.Run alg.program w.a w.b Models.parts_grid_fsync_perpetual.visibility.range,
        e.conf 0 = startConfig Models.parts_grid_fsync_perpetual.start alg.program w
          Models.parts_grid_fsync_perpetual.visibility.range ∧
        env Models.parts_grid_fsync_perpetual e ∧ Models.parts_grid_fsync_perpetual.scheduler.run e ∧
        ∃ v T, ∀ t, T ≤ t → ∀ i, (e.conf t i).1.1 ≠ v := by
  obtain ⟨e, h0, henv, hrun, -, D, hD⟩ :=
    GridOneRobot.not_explores_one Models.parts_grid_fsync_perpetual rfl rfl rfl
      Assumptions.Engine.Exclusivity.Towers.admitsSolo (le_refl 1) (by decide) alg h1
  exact ⟨GridOneRobot.grid9, by decide, by decide, e, h0, henv, hrun, D, 0,
    fun t _ i => hD t i⟩

end MobilityMatters.Survey.ExplorationLuminous.GridSmallTeamFails
