module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Multiplicity

@[expose] public section

/-!
# The robots on graphs: multiplicity detection `none`

The value `none`: a node reads empty or not.
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Multiplicity.None

/-- **Multiplicity detection `none`**. -/
def meaning : Multiplicity.Meaning where
  reading := fun c => min c 1

end MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Multiplicity.None
