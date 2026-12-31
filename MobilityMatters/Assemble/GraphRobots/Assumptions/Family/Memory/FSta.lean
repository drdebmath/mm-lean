module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Memory

@[expose] public section

/-!
# The robots on graphs: the memory `fsta`

The value `fsta` (`LightAccess.own`): the robot reads its own light only; the light is its only memory (one state).

The meaning is the **plain reading** of the value (since 13 Nov 2026, stage 2 of the split;
the pilot wrote it in the old engine's guarded form).  It is the old engine's reading at this
value up to propositional equality: `Assemble/GraphRobots/SplitCheck.lean` proves the two
meanings equal by extensionality, and the composed models equal to the old engine's.
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Memory.FSta

open MobilityMatters.Common

/-- **FSta**: the algorithms the memory `fsta` admits. -/
def meaning : Memory.Meaning where
  admissible _ s := s = 1

/-- The memory `fsta` admits exactly the algorithms with s = 1. -/
theorem admissible_iff (c s : ℕ) : meaning.admissible c s ↔ s = 1 :=
  Iff.rfl

end MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Memory.FSta
