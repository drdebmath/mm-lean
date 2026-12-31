module

public import MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation

@[expose] public section

/-!
# Programmable matter: orientation `direction`

The value `direction`: the particles agree on one lattice direction, not on handedness.

The meaning is the plain reading of the value.  `Assemble/Matter/SplitCheck.lean` proves it
equal to the old engine's reading (`Assemble/Matter.lean`) at this value.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.Direction

open MobilityMatters.Common
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Matter

/-- **A common direction**: every particle's local direction `0` is the same global direction. -/
def meaning : Orientation.Meaning where
  holds adv := CommonDirection adv

theorem admitsAligned : meaning.AdmitsAligned := fun {_} _ _ => rfl

end MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.Direction
