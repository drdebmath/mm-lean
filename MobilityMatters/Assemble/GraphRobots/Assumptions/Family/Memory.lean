module

public import MobilityMatters.Assemble.GraphRobots.Core

@[expose] public section

/-!
# The robots on graphs: the axis `memory`

The axis `memory` of the family `exploration-luminous` (survey ids `oblivious`, `fsta`,
`fcom`, `lights`; the values of `Common.LightAccess`): what a robot remembers.  The engine
reads it as a condition on the number of colours and of states of an algorithm.

Part of the split of the graph-robot engine by assumption
(`ownscratch/assumption-split/design.md`): the **axis** file defines what the engine reads
of the axis (the structure `Meaning`), and imports the core only; each **value** has its
own file, which imports this one.
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Memory

open MobilityMatters.Common

/-- What the engine reads of the memory: which numbers of colours and states an
algorithm may have. -/
structure Meaning where
  /-- the algorithms with `c` colours and `s` states the memory admits -/
  admissible : ℕ → ℕ → Prop

end MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Memory
