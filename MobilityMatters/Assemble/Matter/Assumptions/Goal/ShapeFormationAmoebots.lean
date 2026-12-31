module

public import MobilityMatters.Assemble.Matter.Assumptions.Goal
public import MobilityMatters.Survey.ShapeFormationAmoebots.Goal

@[expose] public section

/-!
# Programmable matter: the goal of the family `shape-formation-amoebots`

The family's task (the branch `.shapeFormation` of the old engine's `MatterTask` and `MatterTaskAt`) and its
input condition (the branch of the old `familyInput`).  `Assemble/Matter/SplitCheck.lean` proves
that they are the old engine's.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Goal.ShapeFormationAmoebots

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Specs
open MobilityMatters.Schedule
open AtlasAxis
open MobilityMatters.Assemble.Matter

/-- The goal of the family `shape-formation-amoebots`: the particles form the target shape ([DiLuna2020Shape]); the input is a finite connected target of the size of the team. -/
def meaning : Goal.Meaning where
  task p w e := Survey.ShapeFormationAmoebots.ExecGoal e w.target
  taskAt p w e T := by
    classical
    exact Specs.IsTranslateOf (occupiedNodes (fun i => (e.conf T i).1.1)) w.target ∧
      ∀ t ≥ T, occupiedNodes (fun i => (e.conf t i).1.1) =
        occupiedNodes (fun i => (e.conf T i).1.1)
  input w := w.target.Finite ∧ w.target.ncard = w.n ∧
      MobilityMatters.Matter.ConnectedShape w.target

end MobilityMatters.Assemble.Matter.Assumptions.Goal.ShapeFormationAmoebots
