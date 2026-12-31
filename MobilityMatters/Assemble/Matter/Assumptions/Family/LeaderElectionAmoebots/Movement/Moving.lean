module

public import MobilityMatters.Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement

@[expose] public section

/-!
# Programmable matter: movement `moving`

The value `moving`: the particles may expand and contract.

The meaning is the plain reading of the value.  `Assemble/Matter/SplitCheck.lean` proves it
equal to the old engine's reading (`Assemble/Matter.lean`) at this value.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Moving

open MobilityMatters.Common
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Matter

/-- **Moving**: `Problems.Moving`. -/
def meaning : Movement.Meaning where
  holds occ := Moving occ

theorem free : meaning.Free := fun _ => trivial

end MobilityMatters.Assemble.Matter.Assumptions.Family.LeaderElectionAmoebots.Movement.Moving
