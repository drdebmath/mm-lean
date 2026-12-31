module

public import MobilityMatters.Assemble.Matter.Assumptions.Goal

@[expose] public section

/-!
# Programmable matter: the goal of the family `compression-amoebots`

The family's task (the branch `.compression` of the old engine's `MatterTask` and `MatterTaskAt`) and its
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

/-- The **compression** task: in some round, the configuration is `α`-compressed,
that is, its perimeter is at most `α` times the smallest one a configuration of
the same size may have.  This is the deterministic reading of the specification
`Specs.Compresses`. -/
def CompressionTask {k q : ℕ} {p : MatterProgram k q} (w : MatterInstance)
    (e : Execution (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n)) : Prop :=
  ∃ t, (Specs.perimeter (configOf e t) : ℝ)
      ≤ w.α * (Specs.minPerimeter (configOf e t).card : ℝ)

end MobilityMatters.Assemble.Matter

namespace MobilityMatters.Assemble.Matter.Assumptions.Goal.CompressionAmoebots

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Specs
open MobilityMatters.Schedule
open AtlasAxis
open MobilityMatters.Assemble.Matter

/-- The goal of the family `compression-amoebots`: the configuration is compressed ([Cannon2016Compression]); the deterministic reading of `Specs.Compresses`. -/
def meaning : Goal.Meaning where
  task p w e := CompressionTask w e
  taskAt p w e T := by
    classical
    exact (Specs.perimeter (configOf e T) : ℝ) ≤
      w.α * (Specs.minPerimeter (configOf e T).card : ℝ)
  input w := 1 < w.α

end MobilityMatters.Assemble.Matter.Assumptions.Goal.CompressionAmoebots
