module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Start

@[expose] public section

/-!
# The robots on graphs: the start policy `designated`

The policy `designated`: the algorithm chooses the start ([Ooshita2022Ring], [Nagahama2022Grid]).
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Start.Designated

/-- **The start policy `designated`**. -/
def meaning : Start.Meaning where
  ok pos := True
  pick program adversary := program
  allows program pos := pos = program
  designatedLights := true

end MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Start.Designated
