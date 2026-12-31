module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Memory

@[expose] public section

/-!
# The robots on graphs: the memory `oblivious`

The value `oblivious` (`LightAccess.none`): no light and no memory: one colour and one state ([Flocchini2016Constant], §2).

The meaning is the **plain reading** of the value (since 13 Nov 2026, stage 2 of the split;
the pilot wrote it in the old engine's guarded form).  It is the old engine's reading at this
value up to propositional equality: `Assemble/GraphRobots/SplitCheck.lean` proves the two
meanings equal by extensionality, and the composed models equal to the old engine's.
-/

namespace MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Memory.Oblivious

open MobilityMatters.Common

/-- **Oblivious**: the algorithms the memory `oblivious` admits. -/
def meaning : Memory.Meaning where
  admissible c s := c = 1 ∧ s = 1

/-- The memory `oblivious` admits exactly the algorithms with c = 1 and s = 1. -/
theorem admissible_iff (c s : ℕ) : meaning.admissible c s ↔ c = 1 ∧ s = 1 :=
  Iff.rfl

end MobilityMatters.Assemble.GraphRobots.Assumptions.Family.Memory.Oblivious
