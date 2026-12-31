module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Problems.Other

@[expose] public section

/-!
# Programmable matter: the axis `space`

The axis `space` of the family `hybrid-shape-formation` (survey ids `3d`, `2d`): the space the
tiles live in.  The engine reads whether the space is the planar one (the triangular lattice):
the face-centred cubic lattice has no Look–Compute–Move engine, so the instances of a 3d
variant are excluded rather than read as planar ones.

Part of the split of the programmable-matter engine by assumption
(`ownscratch/assumption-split-matter/inventory.md`): the **axis** file defines what the engine
reads of the axis (the structure `Meaning`) and the properties of meanings that generic lemmas
use; each **value** has its own file, which imports this one.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Family.HybridShapeFormation.Space

open MobilityMatters.Problems
open MobilityMatters.Assemble.Matter

/-- What the engine reads of the space. -/
structure Meaning where
  /-- the nodes of the space, in the face-centred cubic lattice -/
  nodes : Set (ℤ × ℤ × ℤ)
  /-- whether the space is the planar one, which the amoebot engine models -/
  planar : Prop

end MobilityMatters.Assemble.Matter.Assumptions.Family.HybridShapeFormation.Space
