module

public import MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation

@[expose] public section

/-!
# Programmable matter: orientation `full`

The value `full`: the particles agree on all six directions (a compass).

The meaning is the plain reading of the value.  `Assemble/Matter/SplitCheck.lean` proves it
equal to the old engine's reading (`Assemble/Matter.lean`) at this value.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.Full

open MobilityMatters.Common
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Matter

/-- **A full common orientation**: every particle maps its local directions to the same global ones. -/
def meaning : Orientation.Meaning where
  holds adv := FullOrientation adv

theorem admitsAligned : meaning.AdmitsAligned := fun {_} _ _ => rfl

end MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.Full
