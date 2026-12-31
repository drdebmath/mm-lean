module

public import MobilityMatters.Assemble.Matter.Assumptions.Model.Algorithm

@[expose] public section

/-!
# Programmable matter: algorithm `randomized`

The value `randomized`: the particles flip fair coins.

The meaning is the plain reading of the value.  `Assemble/Matter/SplitCheck.lean` proves it
equal to the old engine's reading (`Assemble/Matter.lean`) at this value.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Model.Algorithm.Randomized

open MobilityMatters.Matter
open MobilityMatters.Assemble.Matter

/-- **Randomized**: `Matter.RandomizedRule`. -/
def meaning : Algorithm.Meaning where
  rule I O := RandomizedRule I O

end MobilityMatters.Assemble.Matter.Assumptions.Model.Algorithm.Randomized
