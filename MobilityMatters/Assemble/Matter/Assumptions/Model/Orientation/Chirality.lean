module

public import MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation

@[expose] public section

/-!
# Programmable matter: orientation `chirality`

The value `chirality`: the particles agree on the clockwise order.

The meaning is the plain reading of the value.  `Assemble/Matter/SplitCheck.lean` proves it
equal to the old engine's reading (`Assemble/Matter.lean`) at this value.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.Chirality

open MobilityMatters.Common
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Matter

/-- **Common chirality**: no particle is reflected. -/
def meaning : Orientation.Meaning where
  holds adv := CommonChirality adv

theorem admitsAligned : meaning.AdmitsAligned := fun {_} _ => rfl

theorem ofChirality : meaning.OfChirality := fun _ h => h

end MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.Chirality
