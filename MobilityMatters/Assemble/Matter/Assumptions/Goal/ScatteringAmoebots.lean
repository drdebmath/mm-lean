module

public import MobilityMatters.Assemble.Matter.Assumptions.Goal
public import MobilityMatters.Survey.ScatteringAmoebots.Goal

@[expose] public section

/-!
# Programmable matter: the goal of the family `scattering-amoebots`

The family's task (the branch `.scattering` of the old engine's `MatterTask` and `MatterTaskAt`) and its
input condition (the branch of the old `familyInput`).  `Assemble/Matter/SplitCheck.lean` proves
that they are the old engine's.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Goal.ScatteringAmoebots

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Specs
open MobilityMatters.Schedule
open AtlasAxis
open MobilityMatters.Assemble.Matter

/-- The goal of the family `scattering-amoebots`: the particles scatter ([Navarra2025Scattering]). -/
def meaning : Goal.Meaning where
  task p w e := Survey.ScatteringAmoebots.ExecGoal e
  taskAt p w e T := by
    classical
    exact (∀ x ∈ occupiedNodes (fun i => (e.conf T i).1.1),
        ∀ y ∈ occupiedNodes (fun i => (e.conf T i).1.1), ¬ lattice.Adj x y) ∧
      ∀ t ≥ T, occupiedNodes (fun i => (e.conf t i).1.1) =
        occupiedNodes (fun i => (e.conf T i).1.1)
  input w := Survey.ScatteringAmoebots.ContractedInit w.init

end MobilityMatters.Assemble.Matter.Assumptions.Goal.ScatteringAmoebots
