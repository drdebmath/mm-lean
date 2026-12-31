module

public import MobilityMatters.Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement

@[expose] public section

/-!
# Programmable matter: movement `stationary`

The value `stationary`: no particle ever expands or contracts.

The meaning is the plain reading of the value.  `Assemble/Matter/SplitCheck.lean` proves it
equal to the old engine's reading (`Assemble/Matter.lean`) at this value.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Stationary

open MobilityMatters.Common
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Matter

/-- **Stationary**: `Problems.Stationary`. -/
def meaning : Movement.Meaning where
  holds occ := Stationary occ

theorem pins : meaning.Pins := fun _ h => h

end MobilityMatters.Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Stationary
