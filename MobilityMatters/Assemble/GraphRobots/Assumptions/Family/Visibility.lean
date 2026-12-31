module

public import MobilityMatters.Assemble.GraphRobots.Core

@[expose] public section

/-!
# The robots on graphs: the axis `visibility`

The axis `visibility` of the family `exploration-luminous` (survey ids `phi-1`, `phi-2`,
`phi-3`): the range `φ` of the φ-hop view, which is a parameter of the system of the
topology.

Part of the split of the graph-robot engine by assumption
(`ownscratch/assumption-split/design.md`): the **axis** file defines what the engine reads
of the axis (the structure `Meaning`), and imports the core only; each **value** has its
own file, which imports this one.
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Visibility

/-- What the engine reads of the visibility: the range of the view. -/
structure Meaning where
  /-- the range `φ` of the view, in hops -/
  range : ℕ

end MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Visibility
