module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Start

@[expose] public section

/-!
# The robots on graphs: the start policy `tower-free`

The policy `tower-free`: the adversary chooses a start without towers ([Flocchini2013Ring], [Devismes2012Grid]).
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Start.TowerFree

/-- **The start policy `tower-free`**. -/
def meaning : Start.Meaning where
  ok pos := Function.Injective pos
  pick program adversary := adversary
  allows program pos := Function.Injective pos
  designatedLights := false

end MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Start.TowerFree
