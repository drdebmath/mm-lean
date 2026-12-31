module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal
public import MobilityMatters.Survey.ExplorationLuminous.Goal

@[expose] public section

/-!
# The robots on graphs: the goal `perpetual` of `exploration-luminous`

The value `perpetual` of `exploration-luminous`: every node is visited infinitely often by
a robot that has not crashed, for every crash data of at most `f` robots
([Ooshita2024Crash], §3; `PerpetualGoalWithCrashes`).
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal.ExplorationLuminous.Perpetual

open MobilityMatters.Common
open MobilityMatters.Assemble.GraphRobots

/-- **The goal `perpetual`**. -/
def meaning : Goal.Meaning where
  run f {_} {_} {_} {_} e := ∀ d : CrashData e, AtMostFaulty f d.crashed →
    Survey.ExplorationLuminous.PerpetualGoalWithCrashes e.conf
      (fun t r => r ∉ d.crashed ∨ d.crashAt r > t)

end MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal.ExplorationLuminous.Perpetual
