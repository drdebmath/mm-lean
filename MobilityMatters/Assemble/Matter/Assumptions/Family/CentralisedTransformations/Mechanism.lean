module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Problems.Other

@[expose] public section

/-!
# Programmable matter: the axis `mechanism`

The axis `mechanism` of the family `centralised-transformations` (survey ids `rotation`,
`sliding`): how a module may move.  Its meaning is the move relation of the modules.

Part of the split of the programmable-matter engine by assumption
(`ownscratch/assumption-split-matter/inventory.md`): the **axis** file defines what the engine
reads of the axis (the structure `Meaning`) and the properties of meanings that generic lemmas
use; each **value** has its own file, which imports this one.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Family.CentralisedTransformations.Mechanism

open MobilityMatters.Problems
open MobilityMatters.Assemble.Matter

/-- What the centralised model reads of the mechanism: the move relation. -/
structure Meaning where
  /-- `move S p p'`: in the shape `S`, the module at `p` may move to `p'` -/
  move : Set (ℤ × ℤ) → (ℤ × ℤ) → (ℤ × ℤ) → Prop

end MobilityMatters.Assemble.Matter.Assumptions.Family.CentralisedTransformations.Mechanism
