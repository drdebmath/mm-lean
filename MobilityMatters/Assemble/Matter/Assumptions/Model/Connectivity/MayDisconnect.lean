module

public import MobilityMatters.Assemble.Matter.Assumptions.Model.Connectivity

@[expose] public section

/-!
# Programmable matter: connectivity `may-disconnect`

The value `may-disconnect`: the system may disconnect temporarily.

The meaning is the plain reading of the value.  `Assemble/Matter/SplitCheck.lean` proves it
equal to the old engine's reading (`Assemble/Matter.lean`) at this value.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Model.Connectivity.MayDisconnect

open MobilityMatters.Common
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Matter

/-- **May disconnect**: connected at the beginning and at the endpoint. -/
def meaning : Connectivity.Meaning where
  holds T S := ConnectedAtEnds T S

theorem ofStays : meaning.OfStays := fun T _ h => h.connectedAtEnds T

end MobilityMatters.Assemble.Matter.Assumptions.Model.Connectivity.MayDisconnect
