module

public import MobilityMatters.Assemble.GraphRobots.Core

@[expose] public section

/-!
# The robots on graphs: frame consistency

Whether a robot keeps its handedness from round to round (`perRound`: any frame in every
round; `perRobot`: each robot keeps its clockwise sense).  Not a survey axis: a condition
of a source's algorithm, set by the generator's table `GRAPHROBOT_FRAME_CONSISTENCY`; read
on the triangular grid only.

Part of the split of the graph-robot engine by assumption
(`ownscratch/assumption-split/design.md`): the **axis** file defines what the engine reads
of the axis (the structure `Meaning`), and imports the core only; each **value** has its
own file, which imports this one.
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.FrameConsistency

/-- What the engine reads of the frame consistency: whether each robot keeps its
handedness. -/
structure Meaning where
  /-- each robot keeps its handedness -/
  perRobot : Prop

end MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.FrameConsistency
