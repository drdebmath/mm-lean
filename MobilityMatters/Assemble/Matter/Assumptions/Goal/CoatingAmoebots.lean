module

public import MobilityMatters.Assemble.Matter.Assumptions.Goal

@[expose] public section

/-!
# Programmable matter: the goal of the family `coating-amoebots`

The family's task (the branch `.coating` of the old engine's `MatterTask` and `MatterTaskAt`) and its
input condition (the branch of the old `familyInput`).  `Assemble/Matter/SplitCheck.lean` proves
that they are the old engine's.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Goal.CoatingAmoebots

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Specs
open MobilityMatters.Schedule
open AtlasAxis
open MobilityMatters.Assemble.Matter

/-- The goal of the family `coating-amoebots`: the particles coat the object ([Derakhshandeh2017Coating]). -/
def meaning : Goal.Meaning where
  task p w e := Specs.Coats w.object (fun t => occupiedNodes (fun i => (e.conf t i).1.1))
  taskAt p w e T := by
    classical
    exact ∃ ℓ, (∀ x i, 1 ≤ i → i ≤ ℓ → Specs.InLayer w.object i x →
      x ∈ occupiedNodes (fun i => (e.conf T i).1.1)) ∧
      ∀ x ∈ occupiedNodes (fun i => (e.conf T i).1.1), ∃ i,
        1 ≤ i ∧ i ≤ ℓ + 1 ∧ Specs.InLayer w.object i x
  input w := True

end MobilityMatters.Assemble.Matter.Assumptions.Goal.CoatingAmoebots
