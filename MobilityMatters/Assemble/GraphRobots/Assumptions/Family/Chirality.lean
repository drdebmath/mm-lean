module

public import MobilityMatters.Assemble.GraphRobots.Core

@[expose] public section

/-!
# The robots on graphs: the axis `chirality`

The axis `chirality` of the family `exploration-luminous` (survey ids `none`, `common`):
whether the robots agree on the clockwise direction.  The engine reads it as a switch:
when it is on, the adversary may give a robot only an **oriented** frame, and which frames
are oriented is the topology's (`Graphs.RingChirality.Allowed` on a ring,
`Graphs.TriFrame.Oriented` on the triangular grid, the orientation `+1` for the papers'
view of the ring).

Part of the split of the graph-robot engine by assumption
(`ownscratch/assumption-split/design.md`): the **axis** file defines what the engine reads
of the axis (the structure `Meaning`), and imports the core only; each **value** has its
own file, which imports this one.
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Chirality

/-- What the engine reads of the chirality: whether the frames must be oriented. -/
structure Meaning where
  /-- the robots agree on the chirality -/
  common : Prop

end MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Chirality
