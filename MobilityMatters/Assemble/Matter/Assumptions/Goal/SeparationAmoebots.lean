module

public import MobilityMatters.Assemble.Matter.Assumptions.Goal

@[expose] public section

/-!
# Programmable matter: the goal of the family `separation-amoebots`

The family's task (the branch `.separation` of the old engine's `MatterTask` and `MatterTaskAt`) and its
input condition (the branch of the old `familyInput`).  `Assemble/Matter/SplitCheck.lean` proves
that they are the old engine's.
-/

-- Moved verbatim (full names unchanged) from `Assemble/Matter.lean` on 13 Nov 2026:
-- the task of the family, which the old engine's `MatterTask` names.
namespace MobilityMatters.Assemble.Matter

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Specs
open MobilityMatters.Schedule
open AtlasAxis

/-- The **colour** of the node `x` in the configuration of the execution: the
colour of the particle whose **head** is at `x`. -/
noncomputable def nodeColour {k q : ℕ} {p : MatterProgram k q} (w : MatterInstance)
    (e : Execution (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n)) (t : ℕ) (x : Node) : Bool :=
  if h : ∃ i, (e.conf t i).1.1.head = x then w.colour (Classical.choose h) else false

/-- The **separation** task: in some round, the configuration is `α`-compressed
and has at most `h` neighbouring pairs of particles of different colours.  This
is the deterministic reading of the specification `Specs.SeparatesColours`. -/
def SeparationTask {k q : ℕ} {p : MatterProgram k q} (w : MatterInstance)
    (e : Execution (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n)) : Prop :=
  ∃ t, (Specs.perimeter (configOf e t) : ℝ)
      ≤ w.α * (Specs.minPerimeter (configOf e t).card : ℝ) ∧
    Specs.heteroPairs (configOf e t) (nodeColour w e t) ≤ w.h

end MobilityMatters.Assemble.Matter

namespace MobilityMatters.Assemble.Matter.Assumptions.Goal.SeparationAmoebots

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Specs
open MobilityMatters.Schedule
open AtlasAxis
open MobilityMatters.Assemble.Matter

/-- The goal of the family `separation-amoebots`: the coloured particles are separated ([Cannon2019Separation]); the deterministic reading of `Specs.SeparatesColours`. -/
def meaning : Goal.Meaning where
  task p w e := SeparationTask w e
  taskAt p w e T := by
    classical
    exact (Specs.perimeter (configOf e T) : ℝ) ≤
      w.α * (Specs.minPerimeter (configOf e T).card : ℝ) ∧
      Specs.heteroPairs (configOf e T) (nodeColour w e T) ≤ w.h
  input w := 1 < w.α

end MobilityMatters.Assemble.Matter.Assumptions.Goal.SeparationAmoebots
