module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Visibility

@[expose] public section

/-!
# The robots on graphs: the visibility `phi-2`

The value `phi-2`: a robot sees the robots within 2 hops ([Das2016Lights], §1).
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Visibility.Phi2

/-- **φ = 2**. -/
def meaning : Visibility.Meaning where
  range := 2

end MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Visibility.Phi2
