module

public import MobilityMatters.Assemble.Matter.Assumptions.Family.HybridShapeFormation.Space

@[expose] public section

/-!
# Programmable matter: space `2d`

The value `2d`: the triangular lattice, embedded in the fcc lattice.

The meaning is the plain reading of the value.  `Assemble/Matter/SplitCheck.lean` proves it
equal to the old engine's reading (`Assemble/Matter.lean`) at this value.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Family.HybridShapeFormation.Space.TwoD

open MobilityMatters.Problems
open MobilityMatters.Assemble.Matter

/-- **Two dimensions**: the triangular lattice embedded in the fcc lattice; planar. -/
def meaning : Space.Meaning where
  nodes := {triToFCC x | x : ℤ × ℤ}
  planar := True

end MobilityMatters.Assemble.Matter.Assumptions.Family.HybridShapeFormation.Space.TwoD
