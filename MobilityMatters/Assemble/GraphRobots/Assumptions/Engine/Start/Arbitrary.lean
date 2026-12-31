module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Start

@[expose] public section

/-!
# The robots on graphs: the start policy `arbitrary`

The policy `arbitrary`: the adversary chooses any start ([Flocchini2008Deployment]).
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Start.Arbitrary

/-- **The start policy `arbitrary`**. -/
def meaning : Start.Meaning where
  ok pos := True
  pick program adversary := adversary
  allows program pos := True
  designatedLights := false

end MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Start.Arbitrary
