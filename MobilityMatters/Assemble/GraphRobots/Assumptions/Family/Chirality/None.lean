module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Chirality

@[expose] public section

/-!
# The robots on graphs: the chirality `none`

The value `none`: the robots do not agree on the clockwise direction; the adversary
chooses any frame ([Darwich2023Torus], §2).

The meaning is the **plain reading** of the value (since 13 Nov 2026, stage 2 of the split;
the pilot wrote it in the old engine's guarded form).  It is the old engine's reading at this
value up to propositional equality: `Assemble/GraphRobots/SplitCheck.lean` proves the two
meanings equal by extensionality, and the composed models equal to the old engine's.
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Chirality.None

/-- **No common chirality**. -/
def meaning : Chirality.Meaning where
  common := False

/-- Without a common chirality the frames are not constrained. -/
theorem not_common : ¬ meaning.common := id

end MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Chirality.None
