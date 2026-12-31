module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal
public import MobilityMatters.Survey.ObliviousExploration.Goal

@[expose] public section

/-!
# The robots on graphs: the goal `terminating` of `oblivious-exploration`

The value `terminating` of `oblivious-exploration`: every node is visited and the
configuration is eventually constant ([Flocchini2013Ring]).
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal.ObliviousExploration.Terminating

open MobilityMatters.Common
open MobilityMatters.Assemble.GraphRobots

/-- **The goal `terminating`**. -/
def meaning : Goal.Meaning where
  run _ {_} {_} {_} {_} e := Survey.ObliviousExploration.TerminatingGoal e.conf

end MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal.ObliviousExploration.Terminating
