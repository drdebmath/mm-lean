module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Visibility

@[expose] public section

/-!
# The robots on graphs: the visibility `phi-3`

The value `phi-3`: a robot sees the robots within 3 hops ([Das2016Lights], §1).
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Visibility.Phi3

/-- **φ = 3**. -/
def meaning : Visibility.Meaning where
  range := 3

end MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Visibility.Phi3
