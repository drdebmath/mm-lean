module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal
public import MobilityMatters.Survey.ObliviousExploration.Goal

@[expose] public section

/-!
# The robots on graphs: the goal `both` of `oblivious-exploration`

The value `both` of `oblivious-exploration`: the terminating goal and the exclusive
perpetual one.
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal.ObliviousExploration.Both

open MobilityMatters.Common
open MobilityMatters.Assemble.GraphRobots

/-- **The goal `both`**. -/
def meaning : Goal.Meaning where
  run _ {_} {_} {_} {_} e := Survey.ObliviousExploration.BothGoal e.conf (runExclusive e)

end MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal.ObliviousExploration.Both
