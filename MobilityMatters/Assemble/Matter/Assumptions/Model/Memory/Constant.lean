module

public import MobilityMatters.Assemble.Matter.Assumptions.Model.Memory

@[expose] public section

/-!
# Programmable matter: memory `constant`

The value `constant`: a constant number of states, and one flag per incident edge.

The meaning is the plain reading of the value.  `Assemble/Matter/SplitCheck.lean` proves it
equal to the old engine's reading (`Assemble/Matter.lean`) at this value.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Model.Memory.Constant

open MobilityMatters.Common
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Matter

/-- **Constant memory**: every program (with its finite state set) is allowed. -/
def meaning : Memory.Meaning where
  admissible _ _ := True

theorem admitsEvery : meaning.AdmitsEvery := fun _ _ => trivial

/-- The rule of the value: `Matter.ConstantMemoryRule`. -/
def rule (View Act Q : Type) [Fintype Q] : Type := ConstantMemoryRule View Act Q

end MobilityMatters.Assemble.Matter.Assumptions.Model.Memory.Constant
