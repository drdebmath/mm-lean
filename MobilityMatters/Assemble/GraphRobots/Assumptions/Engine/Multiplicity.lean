module

public import MobilityMatters.Assemble.GraphRobots.Core

@[expose] public section

/-!
# The robots on graphs: multiplicity detection

What the view says about the number of robots on a node (`none`, `weak`, `strong`); read
by the papers' view of the ring (`Topology/RingWholeView.lean`).  The survey records it for
the plane and the gathering families, not per variant of these families: the default of
the family is used.

Part of the split of the graph-robot engine by assumption
(`ownscratch/assumption-split/design.md`): the **axis** file defines what the engine reads
of the axis (the structure `Meaning`), and imports the core only; each **value** has its
own file, which imports this one.
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Multiplicity

/-- What the engine reads of the multiplicity detection: the reading of a node with `c`
robots. -/
structure Meaning where
  /-- the reading of a node with `c` robots -/
  reading : ℕ → ℕ

end MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.Multiplicity
