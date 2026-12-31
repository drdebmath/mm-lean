module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Multiplicity

@[expose] public section

/-!
# The robots on graphs: multiplicity detection `strong`

The value `strong`: a node reads the number of robots.
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Multiplicity.Strong

/-- **Multiplicity detection `strong`**. -/
def meaning : Multiplicity.Meaning where
  reading := fun c => c

end MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Multiplicity.Strong
