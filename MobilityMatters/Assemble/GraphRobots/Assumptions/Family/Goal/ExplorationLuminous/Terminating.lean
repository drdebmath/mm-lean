module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal
public import MobilityMatters.Survey.ObliviousExploration.Goal

@[expose] public section

/-!
# The robots on graphs: the goal `terminating` of `exploration-luminous`

The value `terminating` of `exploration-luminous`: every node is visited and from some
round on no robot moves or changes its light; termination is read on the configuration,
since the light is the only memory (defect queue items 28 and 32).
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal.ExplorationLuminous.Terminating

open MobilityMatters.Common
open MobilityMatters.Assemble.GraphRobots

/-- **The goal `terminating`**. -/
def meaning : Goal.Meaning where
  run _ {_} {_} {_} {_} e := Survey.ObliviousExploration.TerminatingGoal e.conf

end MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal.ExplorationLuminous.Terminating
