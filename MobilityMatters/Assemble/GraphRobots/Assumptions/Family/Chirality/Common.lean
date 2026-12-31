module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Chirality

@[expose] public section

/-!
# The robots on graphs: the chirality `common`

The value `common`: the robots agree on the clockwise direction, so the adversary may not
flip a robot's frame ([Blin2010Exclusive]; [Bramas2023Chirality]).

The meaning is the **plain reading** of the value (since 13 Nov 2026, stage 2 of the split;
the pilot wrote it in the old engine's guarded form).  It is the old engine's reading at this
value up to propositional equality: `Assemble/GraphRobots/SplitCheck.lean` proves the two
meanings equal by extensionality, and the composed models equal to the old engine's.
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Chirality.Common

/-- **Common chirality**. -/
def meaning : Chirality.Meaning where
  common := True

/-- With a common chirality the frames are oriented. -/
theorem common : meaning.common := trivial

end MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Chirality.Common
