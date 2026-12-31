module

public import MobilityMatters.Assemble.Matter.Assumptions.Family.HybridShapeFormation.Space

@[expose] public section

/-!
# Programmable matter: space `3d`

The value `3d`: the tiles occupy the nodes of the face-centred cubic lattice.

The meaning is the plain reading of the value.  `Assemble/Matter/SplitCheck.lean` proves it
equal to the old engine's reading (`Assemble/Matter.lean`) at this value.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Family.HybridShapeFormation.Space.ThreeD

open MobilityMatters.Problems
open MobilityMatters.Assemble.Matter

/-- **Three dimensions**: the fcc lattice; not planar. -/
def meaning : Space.Meaning where
  nodes := {x | FCCNode x}
  planar := False

end MobilityMatters.Assemble.Matter.Assumptions.Family.HybridShapeFormation.Space.ThreeD
