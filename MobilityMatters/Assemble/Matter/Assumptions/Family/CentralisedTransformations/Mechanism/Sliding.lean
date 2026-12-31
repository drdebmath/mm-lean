module

public import MobilityMatters.Assemble.Matter.Assumptions.Family.CentralisedTransformations.Mechanism

@[expose] public section

/-!
# Programmable matter: mechanism `sliding`

The value `sliding`: a module may also slide one cell along a line of modules.

The meaning is the plain reading of the value.  `Assemble/Matter/SplitCheck.lean` proves it
equal to the old engine's reading (`Assemble/Matter.lean`) at this value.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Family.CentralisedTransformations.Mechanism.Sliding

open MobilityMatters.Problems
open MobilityMatters.Assemble.Matter

/-- **Rotation and sliding**: `Problems.RotationOrSlidingMove`. -/
def meaning : Mechanism.Meaning where
  move := RotationOrSlidingMove

end MobilityMatters.Assemble.Matter.Assumptions.Family.CentralisedTransformations.Mechanism.Sliding
