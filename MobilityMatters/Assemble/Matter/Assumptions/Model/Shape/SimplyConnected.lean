module

public import MobilityMatters.Assemble.Matter.Assumptions.Model.Shape

@[expose] public section

/-!
# Programmable matter: shape `simply-connected`

The value `simply-connected`: a connected start that encloses no empty node.

The meaning is the plain reading of the value.  `Assemble/Matter/SplitCheck.lean` proves it
equal to the old engine's reading (`Assemble/Matter.lean`) at this value.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Model.Shape.SimplyConnected

open MobilityMatters.Common
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Matter

/-- **Simply connected**: connected, and no empty node is enclosed. -/
def meaning : Shape.Meaning where
  holds S := SimplyConnectedShape S

theorem connected : meaning.Connected := fun _ h => h.1

end MobilityMatters.Assemble.Matter.Assumptions.Model.Shape.SimplyConnected
