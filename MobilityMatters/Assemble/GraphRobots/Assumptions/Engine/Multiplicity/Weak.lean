module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Multiplicity

@[expose] public section

/-!
# The robots on graphs: multiplicity detection `weak`

The value `weak`: a node reads `0`, `1`, or `2` for a tower ([Flocchini2013Ring], §2.1).
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Multiplicity.Weak

/-- **Multiplicity detection `weak`**. -/
def meaning : Multiplicity.Meaning where
  reading := fun c => min c 2

end MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Multiplicity.Weak
