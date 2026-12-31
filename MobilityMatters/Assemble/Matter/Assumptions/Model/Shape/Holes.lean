module

public import MobilityMatters.Assemble.Matter.Assumptions.Model.Shape

@[expose] public section

/-!
# Programmable matter: shape `holes`

The value `holes`: a connected start, holes allowed.

The meaning is the plain reading of the value.  `Assemble/Matter/SplitCheck.lean` proves it
equal to the old engine's reading (`Assemble/Matter.lean`) at this value.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Model.Shape.Holes

open MobilityMatters.Common
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Matter

/-- **Holes allowed**: the occupied nodes induce a connected subgraph. -/
def meaning : Shape.Meaning where
  holds S := ConnectedShape S

theorem connected : meaning.Connected := fun _ h => h

theorem ofConnected : meaning.OfConnected := fun _ h => h

end MobilityMatters.Assemble.Matter.Assumptions.Model.Shape.Holes
