module

public import MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.Direction
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.Chirality
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation.Full

@[expose] public section

/-!
# Programmable matter: inclusions between orientations

The inclusions between the values of the axis (the old engine's section "The inclusions between
the values of the axes", restated over the meanings).  A separate file, so that a value file
imports no other value: nothing imports it but the root.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation

open MobilityMatters.Common
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Matter

/-- A full common orientation gives a common direction. -/
theorem full_toDirection {ι : Type} {adv : ι → LocalOrientation} (h : Full.meaning.holds adv) :
    Direction.meaning.holds adv :=
  FullOrientation.commonDirection h

/-- A common direction together with a common chirality is a full common orientation. -/
theorem full_of_direction_chirality {ι : Type} {adv : ι → LocalOrientation}
    (hd : Direction.meaning.holds adv) (hc : Chirality.meaning.holds adv) :
    Full.meaning.holds adv :=
  CommonDirection.full_of_chirality hd hc

end MobilityMatters.Assemble.Matter.Assumptions.Model.Orientation
