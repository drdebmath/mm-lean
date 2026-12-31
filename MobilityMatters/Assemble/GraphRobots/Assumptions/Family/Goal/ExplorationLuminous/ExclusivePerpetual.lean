module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal.ExplorationLuminous.Perpetual

@[expose] public section

/-!
# The robots on graphs: the exclusive perpetual goal of `exploration-luminous`

Node-exclusive perpetual exploration for `exploration-luminous` (hub task #154 P1): every node is
visited infinitely often by a robot that has not crashed (`Perpetual.meaning`), **and** no two
robots ever occupy the same node simultaneously (`runExclusive`).

Exclusion is a conjunct of the goal rather than a run filter (`Exclusivity.Towers` stays in the
environment), so a tower witnesses failure of the goal instead of making a program pass vacuously
([Rauch2021Chirality] §2 p. 97; [Bramas2026AsyncGrid] §2 pp. 2–3; edge exclusivity is not part of
the goal).
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal.ExplorationLuminous.ExclusivePerpetual

open MobilityMatters.Common
open MobilityMatters.Assemble.GraphRobots

/-- **The goal `exclusivePerpetual`**: perpetual exploration and node exclusion on every admitted
run (`Perpetual.meaning.run f e ∧ runExclusive e`). -/
def meaning : Goal.Meaning where
  run f {_} {_} {_} {_} e := Perpetual.meaning.run f e ∧ runExclusive e

end MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Goal.ExplorationLuminous.ExclusivePerpetual
