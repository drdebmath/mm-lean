module

public import MobilityMatters.Assemble.Matter.Assumptions.Family.HybridShapeFormation.Space.ThreeD
public import MobilityMatters.Assemble.Matter.Assumptions.Family.HybridShapeFormation.Space.TwoD

@[expose] public section

/-!
# Programmable matter: inclusions between spaces

The inclusions between the values of the axis (the old engine's section "The inclusions between
the values of the axes", restated over the meanings).  A separate file, so that a value file
imports no other value: nothing imports it but the root.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Family.HybridShapeFormation.Space

open MobilityMatters.Problems
open MobilityMatters.Assemble.Matter

/-- The planar nodes are nodes of the three-dimensional space. -/
theorem twoD_nodes_sub {x : ℤ × ℤ × ℤ} (h : x ∈ TwoD.meaning.nodes) : x ∈ ThreeD.meaning.nodes := by
  obtain ⟨y, rfl⟩ := h
  exact Problems.triToFCC_node y

end MobilityMatters.Assemble.Matter.Assumptions.Family.HybridShapeFormation.Space
