module

public import MobilityMatters.Assemble.Matter.Assumptions.Goal
public import MobilityMatters.Assemble.Matter.Assumptions.Family.HybridShapeFormation.Space

@[expose] public section

/-!
# Programmable matter: the goal of the family `hybrid-shape-formation`

The family's task (the branch `.hybridShapeFormation` of the old engine's `MatterTask` and `MatterTaskAt`) and its
input condition (the branch of the old `familyInput`).  `Assemble/Matter/SplitCheck.lean` proves
that they are the old engine's.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Goal.HybridShapeFormation

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Specs
open MobilityMatters.Schedule
open AtlasAxis
open MobilityMatters.Assemble.Matter

/-- The goal of the family `hybrid-shape-formation`: the tiles form the target shape ([Gmyr2020Tile]), on the planar amoebot engine; the goal reads the family's axis `space`: an instance is an input only when the space is the planar one (the 3d variant has no engine and is excluded, not read as planar).  It takes the meaning of the family's axis
`space`. -/
def meaning (S : Assumptions.Family.HybridShapeFormation.Space.Meaning) : Goal.Meaning where
  task p w e := Specs.FormsShape (fun t => occupiedNodes (fun i => (e.conf t i).1.1)) w.target
  taskAt p w e T := by
    classical
    exact Specs.IsTranslateOf (occupiedNodes (fun i => (e.conf T i).1.1)) w.target ∧
      ∀ t ≥ T, occupiedNodes (fun i => (e.conf t i).1.1) =
        occupiedNodes (fun i => (e.conf T i).1.1)
  input w := S.planar

end MobilityMatters.Assemble.Matter.Assumptions.Goal.HybridShapeFormation
