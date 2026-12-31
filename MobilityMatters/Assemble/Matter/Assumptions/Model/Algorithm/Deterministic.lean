module

public import MobilityMatters.Assemble.Matter.Assumptions.Model.Algorithm

@[expose] public section

/-!
# Programmable matter: algorithm `deterministic`

The value `deterministic`: no random choices.

The meaning is the plain reading of the value.  `Assemble/Matter/SplitCheck.lean` proves it
equal to the old engine's reading (`Assemble/Matter.lean`) at this value.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Model.Algorithm.Deterministic

open MobilityMatters.Matter
open MobilityMatters.Assemble.Matter

/-- **Deterministic**: `Matter.DeterministicRule`. -/
def meaning : Algorithm.Meaning where
  rule I O := DeterministicRule I O

end MobilityMatters.Assemble.Matter.Assumptions.Model.Algorithm.Deterministic
