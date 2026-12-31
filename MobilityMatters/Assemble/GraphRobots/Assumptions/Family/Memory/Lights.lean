module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Memory

@[expose] public section

/-!
# The robots on graphs: the memory `lights`

The value `lights` (`LightAccess.both`): a light of the colours the algorithm declares, read by everyone; the light is the
robot's only memory (one state) ([Das2016Lights], §1; defect queue item 28).

The meaning is the **plain reading** of the value (since 13 Nov 2026, stage 2 of the split;
the pilot wrote it in the old engine's guarded form).  It is the old engine's reading at this
value up to propositional equality: `Assemble/GraphRobots/SplitCheck.lean` proves the two
meanings equal by extensionality, and the composed models equal to the old engine's.
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Memory.Lights

open MobilityMatters.Common

/-- **Lights**: the algorithms the memory `lights` admits. -/
def meaning : Memory.Meaning where
  admissible c s := 1 ≤ c ∧ s = 1

/-- The memory `lights` admits exactly the algorithms with 1 ≤ c and s = 1. -/
theorem admissible_iff (c s : ℕ) : meaning.admissible c s ↔ 1 ≤ c ∧ s = 1 :=
  Iff.rfl

end MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Memory.Lights
