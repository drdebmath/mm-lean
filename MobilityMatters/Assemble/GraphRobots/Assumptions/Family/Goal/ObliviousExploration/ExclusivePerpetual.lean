module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal
public import MobilityMatters.Survey.ObliviousExploration.Goal

@[expose] public section

/-!
# The robots on graphs: the goal `exclusive-perpetual` of `oblivious-exploration`

The value `exclusive-perpetual` of `oblivious-exploration`: every node is visited
infinitely often and no two robots ever share a node ([Blin2010Exclusive]).
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal.ObliviousExploration.ExclusivePerpetual

open MobilityMatters.Common
open MobilityMatters.Assemble.GraphRobots

/-- **The goal `exclusive-perpetual`**. -/
def meaning : Goal.Meaning where
  run _ {_} {_} {_} {_} e := Survey.ObliviousExploration.ExclusivePerpetualGoal e.conf (runExclusive e)

end MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal.ObliviousExploration.ExclusivePerpetual
