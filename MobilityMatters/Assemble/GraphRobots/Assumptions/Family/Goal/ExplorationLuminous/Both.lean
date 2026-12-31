module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal
public import MobilityMatters.Survey.ObliviousExploration.Goal
public import MobilityMatters.Survey.ExplorationLuminous.Goal

@[expose] public section

/-!
# The robots on graphs: the goal `both` of `exploration-luminous`

The value `both` of `exploration-luminous`: the terminating goal and the perpetual one.
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal.ExplorationLuminous.Both

open MobilityMatters.Common
open MobilityMatters.Assemble.GraphRobots

/-- **The goal `both`**. -/
def meaning : Goal.Meaning where
  run _ {_} {_} {_} {_} e := Problems.BothGoals (Survey.ObliviousExploration.TerminatingGoal e.conf)
    (Survey.ExplorationLuminous.PerpetualGoal e.conf)

end MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal.ExplorationLuminous.Both
