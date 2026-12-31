module

public import MobilityMatters.Assemble.Matter.Assumptions.Family.CentralisedTransformations.Mechanism

@[expose] public section

/-!
# Programmable matter: mechanism `rotation`

The value `rotation`: a module rotates 90° around an adjacent module.

The meaning is the plain reading of the value.  `Assemble/Matter/SplitCheck.lean` proves it
equal to the old engine's reading (`Assemble/Matter.lean`) at this value.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Family.CentralisedTransformations.Mechanism.Rotation

open MobilityMatters.Problems
open MobilityMatters.Assemble.Matter

/-- **Rotation**: `Problems.RotationMove`. -/
def meaning : Mechanism.Meaning where
  move := RotationMove

end MobilityMatters.Assemble.Matter.Assumptions.Family.CentralisedTransformations.Mechanism.Rotation
