module

public import MobilityMatters.Assemble.Matter.Assumptions.Model.Connectivity

@[expose] public section

/-!
# Programmable matter: connectivity `connected`

The value `connected`: the system must stay connected.

The meaning is the plain reading of the value.  `Assemble/Matter/SplitCheck.lean` proves it
equal to the old engine's reading (`Assemble/Matter.lean`) at this value.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Model.Connectivity.Connected

open MobilityMatters.Common
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Matter

/-- **Stays connected**: at every time the occupied nodes are connected. -/
def meaning : Connectivity.Meaning where
  holds _ S := StaysConnected S

theorem ofStays : meaning.OfStays := fun _ _ h => h

end MobilityMatters.Assemble.Matter.Assumptions.Model.Connectivity.Connected
