module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.FrameConsistency

@[expose] public section

/-!
# The robots on graphs: frame consistency `perRound`

The value `perRound`: the adversary gives every robot any frame in every round.

The meaning is the **plain reading** of the value (since 13 Nov 2026, stage 2 of the split;
the pilot wrote it in the old engine's guarded form).  It is the old engine's reading at this
value up to propositional equality: `Assemble/GraphRobots/SplitCheck.lean` proves the two
meanings equal by extensionality, and the composed models equal to the old engine's.
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.FrameConsistency.PerRound

/-- **Frame consistency `perRound`**. -/
def meaning : FrameConsistency.Meaning where
  perRobot := False

end MobilityMatters.Assemble.GraphRobots.Assumptions.Engine.FrameConsistency.PerRound
