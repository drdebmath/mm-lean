module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.FrameConsistency

@[expose] public section

/-!
# The robots on graphs: frame consistency `perRobot`

The value `perRobot`: each robot keeps the same clockwise sense in every round ([Das2025Triangular], §2).

The meaning is the **plain reading** of the value (since 13 Nov 2026, stage 2 of the split;
the pilot wrote it in the old engine's guarded form).  It is the old engine's reading at this
value up to propositional equality: `Assemble/GraphRobots/SplitCheck.lean` proves the two
meanings equal by extensionality, and the composed models equal to the old engine's.
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.FrameConsistency.PerRobot

/-- **Frame consistency `perRobot`**. -/
def meaning : FrameConsistency.Meaning where
  perRobot := True

end MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.FrameConsistency.PerRobot
