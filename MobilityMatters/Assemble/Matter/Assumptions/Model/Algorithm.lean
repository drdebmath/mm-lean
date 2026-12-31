module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Matter.Amoebots

@[expose] public section

/-!
# Programmable matter: the axis `algorithm`

The axis `algorithm` of the model `programmable-matter` (survey ids `deterministic`,
`randomized`): whether the particles flip coins.  **The engine does not read it**: the
Look–Compute–Move engine is deterministic and has no coin, so a randomized variant's model is
the deterministic one (a deterministic rule is a randomized rule that ignores the coin).  The
value files state the rule of each value; no model file imports them.

Part of the split of the programmable-matter engine by assumption
(`ownscratch/assumption-split-matter/inventory.md`): the **axis** file defines what the engine
reads of the axis (the structure `Meaning`) and the properties of meanings that generic lemmas
use; each **value** has its own file, which imports this one.
-/

namespace MobilityMatters.Assemble.Matter.Assumptions.Model.Algorithm

open MobilityMatters.Matter
open MobilityMatters.Assemble.Matter

/-- The meaning of a value of the axis: the rule of a particle. -/
structure Meaning where
  /-- the rule, from an input type to an output type -/
  rule : Type → Type → Type

end MobilityMatters.Assemble.Matter.Assumptions.Model.Algorithm
