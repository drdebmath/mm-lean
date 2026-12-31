module

public import MobilityMatters.Assemble.Matter.Assumptions.Goal

@[expose] public section

/-!
# Programmable matter: the goal of the family `convex-hull-amoebots`

The family's task (the branch `.convexHull` of the old engine's `MatterTask` and `MatterTaskAt`) and its
input condition (the branch of the old `familyInput`).  `Assemble/Matter/SplitCheck.lean` proves
that they are the old engine's.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Goal.ConvexHullAmoebots

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Specs
open MobilityMatters.Schedule
open AtlasAxis
open MobilityMatters.Assemble.Matter

/-- The goal of the family `convex-hull-amoebots`: the particles form the convex hull of the object ([Daymude2020Hull]). -/
def meaning : Goal.Meaning where
  task p w e := Specs.FormsConvexHull w.object (fun t => occupiedNodes (fun i => (e.conf t i).1.1))
  taskAt p w e T := by
    classical
    exact occupiedNodes (fun i => (e.conf T i).1.1) = Specs.oDeltaHullNodes w.object ∧
      ∀ t ≥ T, occupiedNodes (fun i => (e.conf t i).1.1) =
        occupiedNodes (fun i => (e.conf T i).1.1)
  input w := True

end MobilityMatters.Assemble.Matter.Assumptions.Goal.ConvexHullAmoebots
