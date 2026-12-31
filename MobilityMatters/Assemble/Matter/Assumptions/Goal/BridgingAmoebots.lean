module

public import MobilityMatters.Assemble.Matter.Assumptions.Goal
public import MobilityMatters.Survey.BridgingAmoebots.Goal

@[expose] public section

/-!
# Programmable matter: the goal of the family `bridging-amoebots`

The family's task (the branch `.bridging` of the old engine's `MatterTask` and `MatterTaskAt`) and its
input condition (the branch of the old `familyInput`).  `Assemble/Matter/SplitCheck.lean` proves
that they are the old engine's.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Goal.BridgingAmoebots

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Specs
open MobilityMatters.Schedule
open AtlasAxis
open MobilityMatters.Assemble.Matter

/-- The goal of the family `bridging-amoebots`: the particles bridge the two sites ([AndresArroyo2018Bridging]). -/
def meaning : Goal.Meaning where
  task p w e := Survey.BridgingAmoebots.ExecBridgeGoal e w.site₁ w.site₂
  taskAt p w e T := by
    classical
    exact ∀ t ≥ T, Survey.BridgingAmoebots.IsBridge w.site₁ w.site₂
      (Survey.BridgingAmoebots.amoebaConfig e t)
  input w := True

end MobilityMatters.Assemble.Matter.Assumptions.Goal.BridgingAmoebots
