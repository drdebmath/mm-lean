module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Visibility

@[expose] public section

/-!
# The robots on graphs: the visibility `phi-1`

The value `phi-1`: a robot sees the robots within 1 hop ([Das2016Lights], §1).
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Visibility.Phi1

/-- **φ = 1**. -/
def meaning : Visibility.Meaning where
  range := 1

end MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Visibility.Phi1
