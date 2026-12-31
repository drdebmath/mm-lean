module

public import MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation

@[expose] public section

/-!
# Programmable matter: orientation `none`

The value `none`: no common orientation and no chirality.

The meaning is the plain reading of the value.  `Assemble/Matter/SplitCheck.lean` proves it
equal to the old engine's reading (`Assemble/Matter.lean`) at this value.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.None

open MobilityMatters.Common
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Matter

/-- **No orientation**: every choice of local orientations is allowed. -/
def meaning : Orientation.Meaning where
  holds adv := NoOrientation adv

theorem admitsAligned : meaning.AdmitsAligned := fun {_} => trivial

theorem ofChirality : meaning.OfChirality := fun _ _ => trivial

end MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.None
