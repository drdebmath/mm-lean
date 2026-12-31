module

public import MobilityMatters.Assemble.Matter.Assumptions.Family.CentralisedTransformations.Mechanism.Rotation
public import MobilityMatters.Assemble.Matter.Assumptions.Family.CentralisedTransformations.Mechanism.Sliding

@[expose] public section

/-!
# Programmable matter: inclusions between mechanisms

The inclusions between the values of the axis (the old engine's section "The inclusions between
the values of the axes", restated over the meanings).  A separate file, so that a value file
imports no other value: nothing imports it but the root.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Family.CentralisedTransformations.Mechanism

open MobilityMatters.Problems
open MobilityMatters.Assemble.Matter

/-- A rotation is a move of the sliding mechanism. -/
theorem rotation_toSliding {S : Set (ℤ × ℤ)} {p p' : ℤ × ℤ} (h : Rotation.meaning.move S p p') :
    Sliding.meaning.move S p p' :=
  Problems.RotationMove.rotationOrSliding h

end MobilityMatters.Assemble.Matter.Assumptions.Family.CentralisedTransformations.Mechanism
