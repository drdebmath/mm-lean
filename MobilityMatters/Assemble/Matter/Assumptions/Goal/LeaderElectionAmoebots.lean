module

public import MobilityMatters.Assemble.Matter.Assumptions.Goal
public import MobilityMatters.Survey.LeaderElectionAmoebots.Goal

@[expose] public section

/-!
# Programmable matter: the goal of the family `leader-election-amoebots`

The family's task (the branch `.leaderElection` of the old engine's `MatterTask` and `MatterTaskAt`) and its
input condition (the branch of the old `familyInput`).  `Assemble/Matter/SplitCheck.lean` proves
that they are the old engine's.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Goal.LeaderElectionAmoebots

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Specs
open MobilityMatters.Schedule
open AtlasAxis
open MobilityMatters.Assemble.Matter

/-- The goal of the family `leader-election-amoebots`: the particles elect a leader ([Derakhshandeh2015Leader]); every instance is an input. -/
def meaning : Goal.Meaning where
  task p w e := Survey.LeaderElectionAmoebots.ExecutionGoal e p.leader
  taskAt p w e T := by
    classical
    exact ∃ a, ∀ t ≥ T, ∀ i, p.leader (e.conf t i).2 ↔ i = a
  input w := True

end MobilityMatters.Assemble.Matter.Assumptions.Goal.LeaderElectionAmoebots
