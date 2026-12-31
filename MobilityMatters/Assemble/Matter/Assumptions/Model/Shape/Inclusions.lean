module

public import MobilityMatters.Assemble.Matter.Assumptions.Model.Shape.Holes
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Shape.SimplyConnected
public import MobilityMatters.Assemble.Matter.Assumptions.Model.Shape.Any

@[expose] public section

/-!
# Programmable matter: inclusions between shapes

The inclusions between the values of the axis (the old engine's section "The inclusions between
the values of the axes", restated over the meanings).  A separate file, so that a value file
imports no other value: nothing imports it but the root.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Model.Shape

open MobilityMatters.Common
open MobilityMatters.Matter
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Matter

/-- A hole-free shape is a shape with holes allowed. -/
theorem simplyConnected_toHoles {S : Set Node} (h : SimplyConnected.meaning.holds S) :
    Holes.meaning.holds S := h.1

theorem holes_toAny {S : Set Node} (_h : Holes.meaning.holds S) :
    Any.meaning.holds S := trivial

end MobilityMatters.Assemble.Matter.Assumptions.Model.Shape
